#![doc = include_str!("../README.md")]

use proc_macro::TokenStream as TokenStreamStd;
use proc_macro2::TokenStream;
use quote::{ToTokens, format_ident, quote};
use syn::{
    Attribute, Error, Expr, FnArg, Generics, Ident, ImplItemConst, ImplItemType, Item, ItemEnum, ItemImpl, ItemStruct,
    ItemTrait, ItemUnion, Meta, Path, PathArguments, PointerMutability, ReceiverKind, Result, Token, TraitItem,
    TraitItemFn, Type, TypePath, WhereClause, braced,
    parse::{Parse, ParseStream},
    parse_macro_input,
    token::Brace,
};

mod kw {
    syn::custom_keyword!(any);
    syn::custom_keyword!(ext);
    syn::custom_keyword!(dbg);
    syn::custom_keyword!(with);
}

/// Zero-boilerplate all standard traits forwarding for **struct**, **enum** and **union**.
///
/// Forwards all standard traits to specified expression.
///
/// # Syntax
///
/// ```text
/// #[ndfwd::all(<expr> with <type>)]
/// struct Any(<type>);
/// ```
///
/// # Examples
///
/// ```rust
/// #[ndfwd::all(self.0 with N)]
/// struct Num<N>(N);
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn all(attr: TokenStreamStd, ty: TokenStreamStd) -> TokenStreamStd {
    let ty = parse_macro_input!(ty as FwdType);
    let attr = parse_macro_input!(attr as FwdAttr);

    let fwds = Fwds::from_ty(&ty, &attr);

    let std_impls = [FwdStd::Ref, FwdStd::Mut];
    let cmp_impls = [FwdCmp::Eq, FwdCmp::EqPartial, FwdCmp::Ord, FwdCmp::OrdPartial];
    let fmt_impls = [
        FwdFmt::Display,
        FwdFmt::Binary,
        FwdFmt::Octal,
        FwdFmt::HexLower,
        FwdFmt::HexUpper,
    ];
    let idx_impls = [FwdIdx::Ref, FwdIdx::Mut];
    let iter_impls = [FwdIter::From, FwdIter::Into, FwdIter::IntoRef, FwdIter::IntoMut];

    let std_impls = std_impls.into_iter().map(|std| ty.std(&attr, &fwds, std));
    let cmp_impls = cmp_impls.into_iter().map(|cmp| ty.cmp(&attr, &fwds, cmp));
    let fmt_impls = fmt_impls.into_iter().map(|fmt| ty.fmt(&attr, &fwds, fmt));
    let idx_impls = idx_impls.into_iter().map(|idx| ty.idx(&attr, &fwds, idx));
    let iter_impls = iter_impls.into_iter().map(|iter| ty.iter(&attr, &fwds, iter));

    quote! {
        #ty

        #(#std_impls)*
        #(#cmp_impls)*
        #(#fmt_impls)*
        #(#idx_impls)*
        #(#iter_impls)*
    }
    .into()
}

/// Zero-boilerplate standard traits forwarding for **struct**, **enum** and **union**.
///
/// Forwards [`AsRef`], [`AsMut`] to specified expression.
///
/// # Syntax
///
/// ```text
/// #[ndfwd::std(<expr> with <type>)]
/// struct Any(<type>);
/// ```
///
/// # Examples
///
/// ```rust
/// #[ndfwd::std(self.0 with i64)]
/// struct Num(i64);
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn std(attr: TokenStreamStd, ty: TokenStreamStd) -> TokenStreamStd {
    let ty = parse_macro_input!(ty as FwdType);
    let attr = parse_macro_input!(attr as FwdAttr);

    let fwds = Fwds::from_ty(&ty, &attr);

    let impls = [FwdStd::Ref, FwdStd::Mut];
    let impls = impls.into_iter().map(|std| ty.std(&attr, &fwds, std));

    quote! {
        #ty

        #(#impls)*
    }
    .into()
}

/// Zero-boilerplate comparison traits forwarding for **struct**, **enum** and **union**.
///
/// Forwards [`PartialEq`], [`Eq`], [`PartialOrd`], [`Ord`] to specified expression.
///
/// # Syntax
///
/// ```text
/// #[ndfwd::cmp(<expr> with <type>)]
/// struct Any(<type>);
/// ```
///
/// # Examples
///
/// ```rust
/// #[ndfwd::cmp(self.0 with i64)]
/// struct Num(i64);
///
/// assert_eq!(Num(1337).eq(&Num(1338)), 1337.eq(&1338));
/// assert_eq!(Num(1337).cmp(&Num(1338)), 1337.cmp(&1338));
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn cmp(attr: TokenStreamStd, ty: TokenStreamStd) -> TokenStreamStd {
    let ty = parse_macro_input!(ty as FwdType);
    let attr = parse_macro_input!(attr as FwdAttr);

    let fwds = Fwds::from_ty(&ty, &attr);

    let impls = [FwdCmp::Eq, FwdCmp::EqPartial, FwdCmp::Ord, FwdCmp::OrdPartial];
    let impls = impls.into_iter().map(|cmp| ty.cmp(&attr, &fwds, cmp));

    quote! {
        #ty

        #(#impls)*
    }
    .into()
}

/// Zero-boilerplate formatting traits forwarding for **struct**, **enum** and **union**.
///
/// Forwards [`Display`](std::fmt::Display), [`Binary`](std::fmt::Binary), [`Octal`](std::fmt::Octal),
/// [`LowerHex`](std::fmt::LowerHex), [`UpperHex`](std::fmt::UpperHex) to specified expression.
///
/// # Syntax
///
/// ```text
/// #[ndfwd::fmt(<expr> with <type>)]
/// struct Any(<type>);
/// ```
///
/// # Examples
///
/// ```rust
/// #[ndfwd::fmt(self.0 with i64)]
/// struct Num(i64);
///
/// assert_eq!(format!("{:}", Num(1337)), format!("{:}", 1337));
/// assert_eq!(format!("{:b}", Num(1337)), format!("{:b}", 1337));
/// assert_eq!(format!("{:o}", Num(1337)), format!("{:o}", 1337));
/// assert_eq!(format!("{:x}", Num(1337)), format!("{:x}", 1337));
/// assert_eq!(format!("{:X}", Num(1337)), format!("{:X}", 1337));
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn fmt(attr: TokenStreamStd, ty: TokenStreamStd) -> TokenStreamStd {
    let ty = parse_macro_input!(ty as FwdType);
    let attr = parse_macro_input!(attr as FwdAttr);

    let fwds = Fwds::from_ty(&ty, &attr);

    let impls = [
        FwdFmt::Display,
        FwdFmt::Binary,
        FwdFmt::Octal,
        FwdFmt::HexLower,
        FwdFmt::HexUpper,
    ];

    let impls = impls.into_iter().map(|fmt| ty.fmt(&attr, &fwds, fmt));

    quote! {
        #ty

        #(#impls)*
    }
    .into()
}

/// Zero-boilerplate index traits forwarding for **struct**, **enum** and **union**.
///
/// Forwards [`std::ops::Index`], [`std::ops::IndexMut`] to specified expression.
///
/// # Syntax
///
/// ```text
/// #[ndfwd::idx(<expr> with <type>)]
/// struct Any(<type>);
/// ```
///
/// # Examples
///
/// ```rust
/// #[ndfwd::idx(self.0 with [u64; 3])]
/// struct Vec3([u64; 3]);
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn idx(attr: TokenStreamStd, ty: TokenStreamStd) -> TokenStreamStd {
    let ty = parse_macro_input!(ty as FwdType);
    let attr = parse_macro_input!(attr as FwdAttr);

    let fwds = Fwds::from_ty(&ty, &attr);

    let impls = [FwdIdx::Ref, FwdIdx::Mut];
    let impls = impls.into_iter().map(|idx| ty.idx(&attr, &fwds, idx));

    quote! {
        #ty

        #(#impls)*
    }
    .into()
}

/// Zero-boilerplate iterators traits forwarding for **struct**, **enum** and **union**.
///
/// Forwards [`FromIterator`] and [`IntoIterator`] (by value, by immutable reference, by mutable reference) to specified expression.
///
/// Requires [`From`] for [`FromIterator`].
///
/// # Syntax
///
/// ```text
/// #[ndfwd::iter(<expr> with <type>)]
/// struct Any(<type>);
/// ```
///
/// # Examples
///
/// ```rust
/// #[ndfwd::iter(self.0 with [u64; 3])]
/// struct Vec3([u64; 3]);
///
/// // Required for FromIterator
/// impl From<[u64; 3]> for Vec3 {
///     fn from(value: [u64; 3]) -> Vec3 {
///         Self(value)
///     }
/// }
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn iter(attr: TokenStreamStd, ty: TokenStreamStd) -> TokenStreamStd {
    let ty = parse_macro_input!(ty as FwdType);
    let attr = parse_macro_input!(attr as FwdAttr);

    let fwds = Fwds::from_ty(&ty, &attr);

    let impls = [FwdIter::From, FwdIter::Into, FwdIter::IntoRef, FwdIter::IntoMut];
    let impls = impls.into_iter().map(|iter| ty.iter(&attr, &fwds, iter));

    quote! {
        #ty

        #(#impls)*
    }
    .into()
}

/// Zero-boilerplate user traits forwarding - declaration site.
///
/// Declares forwardable trait.
///
/// # Related
///
/// - [`def`]
/// - [`as_into`]
/// - [`as_self`]
/// - [`as_expr`]
/// - [`as_map`]
#[proc_macro_attribute]
pub fn decl(attr: TokenStreamStd, decl: TokenStreamStd) -> TokenStreamStd {
    let decl = parse_macro_input!(decl as FwdDecl);
    let attr = parse_macro_input!(attr as FwdDeclAttr);

    let quote = match &attr {
        FwdDeclAttr::Raw(_, _, _) => decl.raw(&attr),
        FwdDeclAttr::Any(_, _, any) => decl.any(any),
    };

    if attr.is_dbg() {
        println!("ndfwd::decl:\n{}", quote);
    }

    quote.into()
}

/// Zero-boilerplate user traits forwarding - definition site.
///
/// Defines forwardable trait.
///
/// # Syntax
///
/// ```text
/// #[ndfwd::def(<expr> with <type>: <trait> <conditions>?)]
/// struct Any(<type>);
///
/// <trait> := <path> | <path>!
/// <conditions> := where [<predicate>,*]
/// ```
///
/// Trait in `<trait>` allows optional `!` for specifying source implementation.
///
/// - Without `!` - forwarded to type implementation.
/// - With `!` (when trait fn has no default implementation) - forwarded to type implementation.
/// - With `!` (when trait fn has default implementation) - forwarded to default implementation.
///
/// # Examples
///
/// ```rust,ignore
/// #[ndfwd::decl]
/// trait Trait {
///     fn function() -> usize;
/// }
///
/// #[ndfwd::def(self.0 with Inner: Trait)]
/// struct Outer(Inner);
/// struct Inner;
///
/// impl Trait for Inner {
///     fn function() -> usize {
///         1337
///     }
/// }
/// ```
///
/// # Related
///
/// - [`decl`]
/// - [`as_into`]
/// - [`as_self`]
/// - [`as_expr`]
/// - [`as_map`]
#[proc_macro_attribute]
pub fn def(attr: TokenStreamStd, def: TokenStreamStd) -> TokenStreamStd {
    let def = parse_macro_input!(def as FwdDef);
    let attr = parse_macro_input!(attr as FwdDefAttr);

    let fwds_ty = match FwdsType::from_def(&def) {
        Ok(val) => val,
        Err(err) => return err.into_compile_error().into(),
    };

    let (ident, self_ty, generics) = (fwds_ty.ident(), fwds_ty.self_ty(), fwds_ty.generics());

    let fwds = match Fwds::from_def(&def, &attr.fwd) {
        Ok(val) => val,
        Err(err) => return err.into_compile_error().into(),
    };

    let ty = &attr.fwd.ty;
    let path = &attr.path;
    let path_ = {
        let mut res = path.clone();

        if let Some(val) = res.segments.last_mut() {
            val.arguments = PathArguments::None
        };

        res
    };
    let defaults = &attr.defaults;

    let sig_predicates = generics.where_clause.as_ref().map(|val| val.predicates.iter());
    let attr_predicates = attr.conditions.as_ref().map(|val| val.predicates.iter());

    let gen_params = &generics.params;
    let gen_where = match (sig_predicates, attr_predicates) {
        (Some(sig), Some(attr)) => quote! { #ty: #path, #(#sig,)* #(#attr,)* },
        (Some(sig), None) => quote! { #ty: #path, #(#sig,)* },
        (None, Some(attr)) => quote! { #ty: #path, #(#attr,)* },
        (None, None) => quote! { #ty: #path, },
    };

    let segs = path.segments.iter().take(path.segments.len().saturating_sub(1));
    let id = match path.segments.last() {
        Some(val) => &val.ident,
        None => {
            return Error::new_spanned(&path.segments, "Failed to forward definition, path is empty")
                .into_compile_error()
                .into();
        },
    };

    let module = format_ident!("__NdFwd{}Impl{}", &id, &ident);
    let macros = format_ident!("__NdFwd{}{}", &id, if attr.ext.is_some() { "Ext" } else { "" });
    let macros = quote! { #(#segs::)*#macros! };

    let types_fwd = attr.items.iter().filter_map(|item| match item {
        FwdDefAttrItem::Type(val) => Some(val),
        _ => None,
    });

    let consts_fwd = attr.items.iter().filter_map(|item| match item {
        FwdDefAttrItem::Const(val) => Some(val),
        _ => None,
    });

    let types_fwd = match types_fwd.clone().any(|_| true) {
        true => quote! { #(#types_fwd)* },
        false => quote! { #macros(@type #self_ty, #ty, (#gen_params), (#gen_where)); },
    };

    let consts_fwd = match consts_fwd.clone().any(|_| true) {
        true => quote! { #(#consts_fwd)* },
        false => quote! { #macros(@const #self_ty, #ty, (#gen_params), (#gen_where)); },
    };

    let fns_fwd = quote! {#macros(@fn #defaults #self_ty, #ty, (#gen_params), (#gen_where));};

    let quote = quote! {
        #def

        #[doc(hidden)]
        #[allow(non_snake_case)]
        mod #module {
            #fwds

            #macros(@impl #self_ty, #ty, (#gen_params), (#gen_where) {
                #consts_fwd
                #types_fwd
                #fns_fwd
            });

            use super::*;

            #[allow(unused_imports)]
            use #path_;
        }
    };

    if attr.dbg.is_some() {
        println!("ndfwd::def:\n{}", quote);
    }

    quote.into()
}

/// Alters expression for [`decl`].
///
/// The resulting forwarding expression: `<expr>.into()`.
///
/// # Example
///
/// ```rust
/// #[ndfwd::decl]
/// trait Trait {
///     #[ndfwd::as_into]
///     fn function() -> Self;
/// }
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn as_into(_: TokenStreamStd, item: TokenStreamStd) -> TokenStreamStd {
    item
}

/// Alters expression for [`decl`].
///
/// The resulting forwarding expression: `<expr>; self`.
///
/// # Example
///
/// ```rust
/// #[ndfwd::decl]
/// trait Trait {
///     #[ndfwd::as_self]
///     fn function(&mut self) -> &mut Self;
/// }
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn as_self(_: TokenStreamStd, item: TokenStreamStd) -> TokenStreamStd {
    item
}

/// Alters expression for [`decl`].
///
/// The resulting forwarding expression: `(<closure>)(<expr>)`.
///
/// # Example
///
/// ```rust
/// #[ndfwd::decl]
/// trait Trait: Sized {
///     #[ndfwd::as_expr(|(a, b)| (Self::from(a), Self::from(b)))]
///     fn function() -> (Self, Self);
/// }
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn as_expr(_: TokenStreamStd, item: TokenStreamStd) -> TokenStreamStd {
    item
}

/// Alters expression for [`decl`].
///
/// The resulting forwarding expression: `<expr>.map(<closure>)`.
///
/// # Example
///
/// ```rust
/// #[ndfwd::decl]
/// trait Trait: Sized {
///     #[ndfwd::as_map(Self::from)]
///     fn function() -> Option<Self>;
/// }
/// ```
///
/// For more info, see [crate-level](crate) documentation.
#[proc_macro_attribute]
pub fn as_map(_: TokenStreamStd, item: TokenStreamStd) -> TokenStreamStd {
    item
}

enum FwdStd {
    Ref,
    Mut,
}

enum FwdCmp {
    Eq,
    EqPartial,
    Ord,
    OrdPartial,
}

enum FwdFmt {
    Display,
    Binary,
    Octal,
    HexLower,
    HexUpper,
}

enum FwdIdx {
    Ref,
    Mut,
}

enum FwdIter {
    From,
    Into,
    IntoRef,
    IntoMut,
}

struct Fwds<'ty, 'attr> {
    ty: FwdsType<'ty>,
    attr: &'attr FwdAttr,
    with_raw: bool,
    with_ref: bool,
    with_mut: bool,
}

enum FwdsType<'ty> {
    Ident(&'ty Ident, &'ty Generics),
    Path(&'ty TypePath, &'ty Generics),
}

enum FwdType {
    Struct(ItemStruct),
    Enum(ItemEnum),
    Union(ItemUnion),
}

#[allow(unused)]
struct FwdAttr {
    expr: Expr,
    with: kw::with,
    ty: Type,
}

struct FwdDecl {
    item: ItemTrait,
}

#[allow(unused)]
enum FwdDeclAttr {
    Raw(Option<kw::dbg>, Option<kw::ext>, Option<Token![?]>),
    Any(Option<kw::dbg>, kw::any, FwdDeclAny),
}

#[allow(unused)]
enum FwdDeclAny {
    Raw,
    Ref(Token![ref], Option<Token![!]>, Option<Token![?]>),
    Mut(Token![mut], Option<Token![!]>, Option<Token![?]>),
}

struct FwdDeclCtx {
    ty: TokenStream,
}

enum FwdDeclAlter {
    Default,
    AsInto,
    AsSelf,
    AsExpr(Expr),
    AsMap(Expr),
}

struct FwdDeclTypes;
struct FwdDeclConsts;
struct FwdDeclFns;

struct FwdDeclArg<'ty> {
    expr: TokenStream,
    ty: &'ty Type,
    kind: FwdDeclArgKind,
}

#[derive(Debug, Clone, Copy)]
enum FwdDeclArgKind {
    Raw,
    Ref,
    Mut,
}

enum FwdDeclArgExpr {
    Raw(TokenStream),
    Alt(TokenStream),
}

enum FwdDef {
    Struct(ItemStruct),
    Enum(ItemEnum),
    Union(ItemUnion),
    Impl(ItemImpl),
}

#[allow(unused)]
struct FwdDefAttr {
    dbg: Option<kw::dbg>,
    ext: Option<kw::ext>,
    fwd: FwdAttr,
    colon: Token![:],
    path: Path,
    defaults: Option<Token![!]>,
    conditions: Option<WhereClause>,
    items: Vec<FwdDefAttrItem>,
}

enum FwdDefAttrItem {
    Type(ImplItemType),
    Const(ImplItemConst),
}

impl Parse for FwdType {
    fn parse(input: ParseStream) -> Result<Self> {
        let item = input.parse::<Item>()?;

        match item {
            Item::Struct(val) => Ok(Self::Struct(val)),
            Item::Enum(val) => Ok(Self::Enum(val)),
            Item::Union(val) => Ok(Self::Union(val)),
            _ => Err(input.error("Failed to find correct item, expected struct, enum or union")),
        }
    }
}

impl Parse for FwdAttr {
    fn parse(input: ParseStream) -> Result<Self> {
        Ok(Self {
            expr: input.parse()?,
            with: input.parse()?,
            ty: input.parse()?,
        })
    }
}

impl Parse for FwdDecl {
    fn parse(input: ParseStream) -> Result<Self> {
        Ok(Self { item: input.parse()? })
    }
}

impl Parse for FwdDeclAttr {
    fn parse(input: ParseStream) -> Result<Self> {
        let dbg = input.parse()?;

        match input.peek(kw::any) {
            true => Ok(Self::Any(dbg, input.parse()?, input.parse()?)),
            false => Ok(Self::Raw(dbg, input.parse()?, input.parse()?)),
        }
    }
}

impl Parse for FwdDeclAny {
    fn parse(input: ParseStream) -> Result<Self> {
        if input.is_empty() {
            return Ok(Self::Raw);
        }

        let lookahead = input.lookahead1();

        if lookahead.peek(Token![ref]) {
            Ok(Self::Ref(input.parse()?, input.parse()?, input.parse()?))
        } else if lookahead.peek(Token![mut]) {
            Ok(Self::Mut(input.parse()?, input.parse()?, input.parse()?))
        } else {
            Err(lookahead.error())
        }
    }
}

impl Parse for FwdDef {
    fn parse(input: ParseStream) -> Result<Self> {
        let item = input.parse::<Item>()?;

        match item {
            Item::Struct(val) => Ok(Self::Struct(val)),
            Item::Enum(val) => Ok(Self::Enum(val)),
            Item::Union(val) => Ok(Self::Union(val)),
            Item::Impl(val) => match &val.trait_ {
                Some((path, _)) => match path.segments.last().is_some_and(|seg| seg.ident == "NdForward") {
                    true => Ok(Self::Impl(val)),
                    false => Err(Error::new_spanned(
                        path,
                        "Failed to find correct NdForward impl marker: ident is expected to be NdForward",
                    )),
                },
                None => Err(Error::new_spanned(val, "Failed to find correct NdForward impl marker")),
            },
            _ => Err(Error::new_spanned(
                item,
                "Failed to find correct item, expected struct, enum, union or impl",
            )),
        }
    }
}

impl Parse for FwdDefAttr {
    fn parse(input: ParseStream) -> Result<Self> {
        let dbg = input.parse()?;
        let ext = input.parse()?;
        let fwd = input.parse()?;
        let colon = input.parse()?;
        let path = input.parse()?;
        let defaults = input.parse()?;
        let conditions = input.parse()?;

        let items = if input.peek(Brace) {
            let content;
            let _ = braced!(content in input);

            let mut items = Vec::new();

            while !content.is_empty() {
                items.push(content.parse()?);
            }

            items
        } else {
            Vec::new()
        };

        Ok(Self {
            dbg,
            ext,
            fwd,
            colon,
            path,
            defaults,
            conditions,
            items,
        })
    }
}

impl Parse for FwdDefAttrItem {
    fn parse(input: ParseStream) -> Result<Self> {
        let lookahead = input.lookahead1();

        if lookahead.peek(Token![type]) {
            input.parse().map(Self::Type)
        } else if lookahead.peek(Token![const]) {
            input.parse().map(Self::Const)
        } else {
            Err(lookahead.error())
        }
    }
}

impl ToTokens for Fwds<'_, '_> {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        let self_ty = self.ty.self_ty();
        let generics = self.ty.generics();
        let expr = &self.attr.expr;
        let ty = &self.attr.ty;

        let (gen_impl, _, gen_where) = generics.split_for_impl();

        if self.with_raw {
            quote! {
                trait Forward {
                    type Type;

                    fn forward(self) -> Self::Type;
                }

                impl #gen_impl Forward for #self_ty #gen_where {
                    type Type = #ty;

                    #[inline]
                    fn forward(self) -> Self::Type {
                        #expr
                    }
                }

            }
            .to_tokens(tokens);
        }

        if self.with_ref {
            quote! {
                trait ForwardRef {
                    type Type;

                    fn forward_ref(&self) -> &Self::Type;
                }

                impl #gen_impl ForwardRef for #self_ty #gen_where {
                    type Type = #ty;

                    #[inline]
                    fn forward_ref(&self) -> &Self::Type {
                        &#expr
                    }
                }
            }
            .to_tokens(tokens);
        }

        if self.with_mut {
            quote! {
                trait ForwardMut {
                    type Type;

                    fn forward_mut(&mut self) -> &mut Self::Type;
                }

                impl #gen_impl ForwardMut for #self_ty #gen_where {
                    type Type = #ty;

                    #[inline]
                    fn forward_mut(&mut self) -> &mut Self::Type {
                        &mut #expr
                    }
                }
            }
            .to_tokens(tokens);
        }
    }
}

impl ToTokens for FwdType {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        match self {
            FwdType::Struct(val) => val.to_tokens(tokens),
            FwdType::Enum(val) => val.to_tokens(tokens),
            FwdType::Union(val) => val.to_tokens(tokens),
        }
    }
}

impl ToTokens for FwdDecl {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        self.item.to_tokens(tokens)
    }
}

impl ToTokens for FwdDef {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        match self {
            FwdDef::Struct(val) => val.to_tokens(tokens),
            FwdDef::Enum(val) => val.to_tokens(tokens),
            FwdDef::Union(val) => val.to_tokens(tokens),
            FwdDef::Impl(val) => val.to_tokens(tokens),
        }
    }
}

impl ToTokens for FwdDeclArgExpr {
    fn to_tokens(&self, tokens: &mut TokenStream) {
        match self {
            FwdDeclArgExpr::Raw(val) => val.to_tokens(tokens),
            FwdDeclArgExpr::Alt(val) => val.to_tokens(tokens),
        }
    }
}

impl Fwds<'_, '_> {
    fn from_ty<'ty, 'attr>(ty: &'ty FwdType, attr: &'attr FwdAttr) -> Fwds<'ty, 'attr> {
        Fwds {
            ty: FwdsType::from_ty(ty),
            attr,
            with_raw: true,
            with_ref: true,
            with_mut: true,
        }
    }

    fn from_def<'def, 'attr>(def: &'def FwdDef, attr: &'attr FwdAttr) -> Result<Fwds<'def, 'attr>> {
        Ok(Fwds {
            ty: FwdsType::from_def(def)?,
            attr,
            with_raw: true,
            with_ref: true,
            with_mut: true,
        })
    }
}

impl FwdsType<'_> {
    fn ident(&self) -> Ident {
        match *self {
            FwdsType::Ident(ident, _) => ident.clone(),
            FwdsType::Path(ty, _) => {
                format_ident!(
                    "{}",
                    ty.path
                        .segments
                        .iter()
                        .fold(String::new(), |acc, seg| format!("{}{}", acc, seg.ident))
                )
            },
        }
    }

    fn self_ty(&self) -> TokenStream {
        match *self {
            FwdsType::Ident(ident, generics) => {
                let (_, gen_type, _) = generics.split_for_impl();

                quote! { #ident #gen_type }
            },
            FwdsType::Path(ty, _) => quote! { #ty },
        }
    }

    fn generics(&self) -> &Generics {
        match self {
            FwdsType::Ident(_, generics) => generics,
            FwdsType::Path(_, generics) => generics,
        }
    }

    fn from_ty(ty: &FwdType) -> FwdsType<'_> {
        match ty {
            FwdType::Struct(ItemStruct { ident, generics, .. }) => FwdsType::Ident(ident, generics),
            FwdType::Enum(ItemEnum { ident, generics, .. }) => FwdsType::Ident(ident, generics),
            FwdType::Union(ItemUnion { ident, generics, .. }) => FwdsType::Ident(ident, generics),
        }
    }

    fn from_def(def: &FwdDef) -> Result<FwdsType<'_>> {
        match def {
            FwdDef::Struct(ItemStruct { ident, generics, .. }) => Ok(FwdsType::Ident(ident, generics)),
            FwdDef::Enum(ItemEnum { ident, generics, .. }) => Ok(FwdsType::Ident(ident, generics)),
            FwdDef::Union(ItemUnion { ident, generics, .. }) => Ok(FwdsType::Ident(ident, generics)),
            FwdDef::Impl(ItemImpl { self_ty, generics, .. }) => match self_ty.as_ref() {
                Type::Path(val) => Ok(FwdsType::Path(val, generics)),
                ty => Err(Error::new_spanned(
                    ty,
                    "Failed to forward definition, expected path for impl type",
                )),
            },
        }
    }
}

impl FwdType {
    fn ident(&self) -> &Ident {
        match self {
            FwdType::Struct(ItemStruct { ident, .. }) => ident,
            FwdType::Enum(ItemEnum { ident, .. }) => ident,
            FwdType::Union(ItemUnion { ident, .. }) => ident,
        }
    }

    fn generics(&self) -> &Generics {
        match self {
            FwdType::Struct(ItemStruct { generics, .. }) => generics,
            FwdType::Enum(ItemEnum { generics, .. }) => generics,
            FwdType::Union(ItemUnion { generics, .. }) => generics,
        }
    }

    fn std(&self, attr: &FwdAttr, _: &Fwds, std: FwdStd) -> TokenStream {
        let ident = self.ident();
        let generics = self.generics();
        let expr = &attr.expr;
        let ty = &attr.ty;

        let gen_params = generics.params.iter();
        let (_, gen_type, gen_where) = generics.split_for_impl();

        match std {
            FwdStd::Ref => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::convert::AsRef<AsRefRet> },
                    None => quote! { where #ty: std::convert::AsRef<AsRefRet> },
                };

                quote! {
                    impl<#(#gen_params,)* AsRefRet: ?Sized> std::convert::AsRef<AsRefRet> for #ident #gen_type #conditions {
                        #[inline]
                        fn as_ref(&self) -> &AsRefRet {
                            #expr.as_ref()
                        }
                    }
                }
            },
            FwdStd::Mut => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::convert::AsMut<AsMutRet> },
                    None => quote! { where #ty: std::convert::AsMut<AsMutRet> },
                };

                quote! {
                    impl<#(#gen_params,)* AsMutRet: ?Sized> std::convert::AsMut<AsMutRet> for #ident #gen_type #conditions {
                        #[inline]
                        fn as_mut(&mut self) -> &mut AsMutRet {
                            #expr.as_mut()
                        }
                    }
                }
            },
        }
    }

    fn cmp(&self, attr: &FwdAttr, fwds: &Fwds, cmp: FwdCmp) -> TokenStream {
        let ident = self.ident();
        let generics = self.generics();
        let ty = &attr.ty;

        let (gen_impl, gen_type, gen_where) = generics.split_for_impl();

        match cmp {
            FwdCmp::Eq => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::cmp::Eq },
                    None => quote! { where #ty: std::cmp::Eq },
                };

                quote! {
                    impl #gen_impl std::cmp::Eq for #ident #gen_type #conditions {}
                }
            },
            FwdCmp::EqPartial => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::cmp::PartialEq },
                    None => quote! { where #ty: std::cmp::PartialEq },
                };

                quote! {
                    impl #gen_impl std::cmp::PartialEq for #ident #gen_type #conditions {
                        #[inline]
                        fn eq(&self, other: &Self) -> bool {
                            #fwds

                            self.forward_ref().eq(other.forward_ref())
                        }
                    }
                }
            },
            FwdCmp::Ord => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::cmp::Ord },
                    None => quote! { where #ty: std::cmp::Ord },
                };

                quote! {
                    impl #gen_impl std::cmp::Ord for #ident #gen_type #conditions {
                        #[inline]
                        fn cmp(&self, other: &Self) -> std::cmp::Ordering {
                            #fwds

                            self.forward_ref().cmp(other.forward_ref())
                        }
                    }
                }
            },
            FwdCmp::OrdPartial => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::cmp::PartialOrd },
                    None => quote! { where #ty: std::cmp::PartialOrd },
                };

                quote! {
                    impl #gen_impl std::cmp::PartialOrd for #ident #gen_type #conditions {
                        #[inline]
                        fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                            #fwds

                            self.forward_ref().partial_cmp(other.forward_ref())
                        }
                    }
                }
            },
        }
    }

    fn fmt(&self, attr: &FwdAttr, _: &Fwds, fmt: FwdFmt) -> TokenStream {
        let ident = self.ident();
        let generics = self.generics();
        let expr = &attr.expr;
        let ty = &attr.ty;

        let (gen_impl, gen_type, gen_where) = generics.split_for_impl();

        let display = match fmt {
            FwdFmt::Display => quote! { std::fmt::Display },
            FwdFmt::Binary => quote! { std::fmt::Binary },
            FwdFmt::Octal => quote! { std::fmt::Octal },
            FwdFmt::HexLower => quote! { std::fmt::LowerHex },
            FwdFmt::HexUpper => quote! { std::fmt::UpperHex },
        };

        let conditions = match gen_where.map(|val| val.predicates.iter()) {
            Some(val) => quote! { where #(#val,)* #ty: #display },
            None => quote! { where #ty: #display },
        };

        quote! {
            impl #gen_impl #display for #ident #gen_type #conditions {
                #[inline]
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    #expr.fmt(f)
                }
            }
        }
    }

    fn idx(&self, attr: &FwdAttr, _: &Fwds, idx: FwdIdx) -> TokenStream {
        let ident = self.ident();
        let generics = self.generics();
        let expr = &attr.expr;
        let ty = &attr.ty;

        let gen_params = generics.params.iter();
        let (_, gen_type, gen_where) = generics.split_for_impl();

        match idx {
            FwdIdx::Ref => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::ops::Index<Idx> },
                    None => quote! { where #ty: std::ops::Index<Idx> },
                };

                quote! {
                    impl<#(#gen_params,)* Idx> std::ops::Index<Idx> for #ident #gen_type #conditions {
                        type Output = <#ty as std::ops::Index<Idx>>::Output;

                        #[inline]
                        fn index(&self, index: Idx) -> &Self::Output {
                            #expr.index(index)
                        }
                    }
                }
            },
            FwdIdx::Mut => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::ops::Index<Idx>, #ty: std::ops::IndexMut<Idx> },
                    None => quote! { where #ty: std::ops::Index<Idx>, #ty: std::ops::IndexMut<Idx> },
                };

                quote! {
                    impl<#(#gen_params,)* Idx> std::ops::IndexMut<Idx> for #ident #gen_type #conditions {
                        #[inline]
                        fn index_mut(&mut self, index: Idx) -> &mut Self::Output {
                            #expr.index_mut(index)
                        }
                    }
                }
            },
        }
    }

    fn iter(&self, attr: &FwdAttr, _: &Fwds, iter: FwdIter) -> TokenStream {
        let ident = self.ident();
        let generics = self.generics();
        let expr = &attr.expr;
        let ty = &attr.ty;

        let gen_params = generics.params.iter();
        let (_, gen_type, gen_where) = generics.split_for_impl();

        match iter {
            FwdIter::From => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where Self: From<#ty>, #(#val,)* #ty: std::iter::FromIterator<Elem> },
                    None => quote! { where Self: From<#ty>, #ty: std::iter::FromIterator<Elem> },
                };

                quote! {
                    impl<#(#gen_params,)* Elem> std::iter::FromIterator<Elem> for #ident #gen_type #conditions {
                        #[inline]
                        fn from_iter<Iter: IntoIterator<Item = Elem>>(iter: Iter) -> Self {
                            <#ty>::from_iter(iter).into()
                        }
                    }
                }
            },
            FwdIter::Into => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* #ty: std::iter::IntoIterator },
                    None => quote! { where #ty: std::iter::IntoIterator },
                };

                quote! {
                    impl<#(#gen_params,)*> std::iter::IntoIterator for #ident #gen_type #conditions {
                        type Item = <#ty as std::iter::IntoIterator>::Item;
                        type IntoIter = <#ty as std::iter::IntoIterator>::IntoIter;

                        #[inline]
                        fn into_iter(self) -> Self::IntoIter {
                            #expr.into_iter()
                        }
                    }
                }
            },
            FwdIter::IntoRef => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* &'reference #ty: std::iter::IntoIterator },
                    None => quote! { where &'reference #ty: std::iter::IntoIterator },
                };

                quote! {
                    impl<'reference, #(#gen_params,)*> std::iter::IntoIterator for &'reference #ident #gen_type #conditions {
                        type Item = <&'reference #ty as std::iter::IntoIterator>::Item;
                        type IntoIter = <&'reference #ty as std::iter::IntoIterator>::IntoIter;

                        #[inline]
                        fn into_iter(self) -> Self::IntoIter {
                            (&#expr).into_iter()
                        }
                    }
                }
            },
            FwdIter::IntoMut => {
                let conditions = match gen_where.map(|val| val.predicates.iter()) {
                    Some(val) => quote! { where #(#val,)* &'reference mut #ty: std::iter::IntoIterator },
                    None => quote! { where &'reference mut #ty: std::iter::IntoIterator },
                };

                quote! {
                    impl<'reference, #(#gen_params,)*> std::iter::IntoIterator for &'reference mut #ident #gen_type #conditions {
                        type Item = <&'reference mut #ty as std::iter::IntoIterator>::Item;
                        type IntoIter = <&'reference mut #ty as std::iter::IntoIterator>::IntoIter;

                        #[inline]
                        fn into_iter(self) -> Self::IntoIter {
                            (&mut #expr).into_iter()
                        }
                    }
                }
            },
        }
    }
}

impl FwdDecl {
    fn raw(&self, attr: &FwdDeclAttr) -> TokenStream {
        let item = &self.item;
        let ident = &item.ident;
        let macros = format_ident!("__NdFwd{}", ident);
        let macros_ext = format_ident!("__NdFwd{}Ext", ident);

        let supertraits = item.supertraits.iter();
        let gen_params = item.generics.params.iter();
        let (_, gen_type, gen_where) = item.generics.split_for_impl();

        let gen_params = quote! { #(#gen_params,)* };

        let gen_where = match gen_where.map(|val| val.predicates.iter()) {
            Some(val) => quote! { where Self: #(#supertraits)+*, #(#val,)* },
            None => quote! { where Self: #(#supertraits)+*, },
        };

        let ctx_fwd = FwdDeclCtx { ty: quote! { $ty } };
        let types_fwd = FwdDeclTypes::from_decl(self, &ctx_fwd);
        let consts_fwd = FwdDeclConsts::from_decl(self, &ctx_fwd);
        let (fns_fwd, fns_fwd_) = match FwdDeclFns::from_decl(self, &ctx_fwd) {
            Ok(val) => val,
            Err(err) => return err.into_compile_error(),
        };

        let pattern = quote! { $self:ty, $ty:ty, ($($gen_params:tt)*), ($($gen_where:tt)*) };
        let payload = quote! {
            (@impl #pattern { $($tokens:tt)* }) => {
                impl <#gen_params $($gen_params)*> #ident #gen_type for $self #gen_where $($gen_where)* {
                    $($tokens)*
                }
            };

            (@type #pattern) => {
                #(#types_fwd)*
            };

            (@const #pattern) => {
                #(#consts_fwd)*
            };

            (@fn #pattern) => {
                #(#fns_fwd)*
            };

            (@fn! #pattern) => {
                #(#fns_fwd_)*
            };
        };

        let macro_impl = quote! {
            #[doc(hidden)]
            #[allow(unused_macros)]
            macro_rules! #macros {
                #payload
            }

            #[allow(unused_imports)]
            pub(crate) use #macros;
        };

        let macro_ext_impl = match attr.is_ext() {
            false => quote! {},
            true => match attr.is_exp() {
                true => quote! {
                    #[doc(hidden)]
                    #[allow(unused_macros)]
                    #[macro_export]
                    macro_rules! #macros_ext {
                        #payload
                    }

                    #[allow(unused_imports)]
                    pub use #macros_ext;
                },
                false => quote! {
                    #[doc(hidden)]
                    #[allow(unused_macros)]
                    #[macro_export]
                    macro_rules! #macros_ext {
                        #payload
                    }
                },
            },
        };

        quote! {
            #self

            #macro_impl
            #macro_ext_impl
        }
    }

    fn any(&self, any: &FwdDeclAny) -> TokenStream {
        let decl = &self.item;

        let ident = &decl.ident;
        let supertraits = decl.supertraits.iter();
        let gen_params = decl.generics.params.iter();
        let (_, gen_type, gen_where) = decl.generics.split_for_impl();

        let ctx_fwd = FwdDeclCtx { ty: quote! { Any } };
        let types_fwd = FwdDeclTypes::from_decl(self, &ctx_fwd);
        let consts_fwd = FwdDeclConsts::from_decl(self, &ctx_fwd);
        let (fns_fwd, fns_fwd_) = FwdDeclFns::from_decl_any(self, &ctx_fwd);

        match any {
            FwdDeclAny::Raw => quote! {
                #self

                impl<#(#gen_params,)* Any: #(#supertraits)+*> #ident #gen_type for Any #gen_where {}
            },
            FwdDeclAny::Ref(_, defaults, sized) => {
                let sized = sized.map(|_| quote! { ?Sized + });

                let fns = match defaults {
                    Some(_) => quote! { #(#fns_fwd_)* },
                    None => quote! { #(#fns_fwd)* },
                };

                quote! {
                    #self

                    impl<#(#gen_params,)* Any: #sized #ident #gen_type> #ident #gen_type for &Any #gen_where {
                        #(#types_fwd)*
                        #(#consts_fwd)*

                        #fns
                    }
                }
            },
            FwdDeclAny::Mut(_, defaults, sized) => {
                let sized = sized.map(|_| quote! { ?Sized + });

                let fns = match defaults {
                    Some(_) => quote! { #(#fns_fwd_)* },
                    None => quote! { #(#fns_fwd)* },
                };

                quote! {
                    #self

                    impl<#(#gen_params,)* Any: #sized #ident #gen_type> #ident #gen_type for &mut Any #gen_where {
                        #(#types_fwd)*
                        #(#consts_fwd)*

                        #fns
                    }
                }
            },
        }
    }
}

impl FwdDeclAttr {
    fn is_dbg(&self) -> bool {
        match self {
            FwdDeclAttr::Raw(dbg, _, _) => dbg.is_some(),
            FwdDeclAttr::Any(dbg, _, _) => dbg.is_some(),
        }
    }

    fn is_ext(&self) -> bool {
        match self {
            FwdDeclAttr::Raw(_, ext, _) => ext.is_some(),
            FwdDeclAttr::Any(_, _, _) => false,
        }
    }

    fn is_exp(&self) -> bool {
        match self {
            FwdDeclAttr::Raw(_, _, exp) => !exp.is_some(),
            FwdDeclAttr::Any(_, _, _) => false,
        }
    }
}

impl FwdDeclAlter {
    fn from_attrs(attrs: &[Attribute]) -> Result<Self> {
        fn expr(attr: &Attribute) -> Result<Expr> {
            match &attr.meta {
                Meta::List(val) => syn::parse2::<Expr>(val.tokens.clone()),
                Meta::Path(val) => Err(Error::new_spanned(val, "Failed to forward as expression, expected expression")),
                Meta::NameValue(val) => {
                    Err(Error::new_spanned(val, "Failed to forward as expression, expected expression"))
                },
            }
        }

        fn check(attr: &Attribute, path: &[&str]) -> bool {
            let segments = &attr.path().segments;

            segments.len() == path.len() && segments.iter().map(|seg| &seg.ident).zip(path).all(|(lhs, rhs)| lhs == rhs)
        }

        let as_into = ["ndfwd", "as_into"];
        let as_self = ["ndfwd", "as_self"];
        let as_expr = ["ndfwd", "as_expr"];
        let as_map = ["ndfwd", "as_map"];

        if attrs.iter().find(|attr| check(attr, &as_into)).is_some() {
            Ok(Self::AsInto)
        } else if attrs.iter().find(|attr| check(attr, &as_self)).is_some() {
            Ok(Self::AsSelf)
        } else if let Some(attr) = attrs.iter().find(|attr| check(attr, &as_expr)) {
            Ok(Self::AsExpr(expr(attr)?))
        } else if let Some(attr) = attrs.iter().find(|attr| check(attr, &as_map)) {
            Ok(Self::AsMap(expr(attr)?))
        } else {
            Ok(Self::Default)
        }
    }
}

impl FwdDeclTypes {
    fn from_decl(decl: &FwdDecl, ctx: &FwdDeclCtx) -> impl Iterator<Item = TokenStream> {
        decl.item.items.iter().filter_map(|item| match item {
            TraitItem::Type(val) => Some({
                let attrs = &val.attrs;
                let ident = &val.ident;

                let (gen_impl, gen_type, _) = val.generics.split_for_impl();

                let id = &decl.item.ident;
                let (_, gen_type_id, _) = decl.item.generics.split_for_impl();

                let ty_ctx = &ctx.ty;

                quote! {
                    #(#attrs)*
                    type #ident #gen_impl = <#ty_ctx as #id #gen_type_id>::#ident #gen_type;
                }
            }),
            _ => None,
        })
    }
}

impl FwdDeclConsts {
    fn from_decl(decl: &FwdDecl, ctx: &FwdDeclCtx) -> impl Iterator<Item = TokenStream> {
        decl.item.items.iter().filter_map(|item| match item {
            TraitItem::Const(val) => Some({
                let attrs = &val.attrs;
                let ident = &val.ident;
                let ty = &val.ty;

                let id = &decl.item.ident;
                let (_, gen_type_id, _) = decl.item.generics.split_for_impl();

                let ty_ctx = &ctx.ty;

                quote! {
                    #(#attrs)*
                    const #ident: #ty = <#ty_ctx as #id #gen_type_id>::#ident;
                }
            }),
            _ => None,
        })
    }
}

impl FwdDeclFns {
    fn from_decl(decl: &FwdDecl, ctx: &FwdDeclCtx) -> Result<(Vec<TokenStream>, Vec<TokenStream>)> {
        fn _impl(item: &TraitItemFn, ctx: &FwdDeclCtx) -> Result<TokenStream> {
            let attrs = &item.attrs;
            let sig = &item.sig;

            let ty_ctx = &ctx.ty;

            let constness = &sig.constness;
            let asyncness = &sig.asyncness;
            let safety = &sig.safety;
            let abi = &sig.abi;
            let ident = &sig.ident;
            let generics = &sig.generics;
            let inputs = &sig.inputs;
            let output = &sig.output;

            let (gen_impl, gen_type, gen_where) = generics.split_for_impl();

            let recv = inputs.iter().find_map(|arg| match arg {
                FnArg::Receiver(val) => Some(val),
                FnArg::Typed(_) => None,
            });

            let inputs = inputs
                .iter()
                .filter_map(|arg| match arg {
                    FnArg::Receiver(_) => None,
                    FnArg::Typed(val) => Some(val),
                })
                .enumerate();

            let args = inputs.clone().map(|(idx, val)| {
                let ident = format_ident!("arg{}", idx);

                let attrs = &val.attrs;
                let ty = &val.ty;

                quote! { #(#attrs)* #ident: #ty }
            });

            let args_expr = inputs
                .clone()
                .map(|(idx, val)| {
                    let ident = format_ident!("arg{}", idx);

                    FwdDeclArgExpr::from_arg(FwdDeclArg {
                        expr: quote! { #ident },
                        ty: &val.ty,
                        kind: FwdDeclArgKind::Raw,
                    })
                })
                .collect::<Result<Vec<FwdDeclArgExpr>>>()?;

            let func = match generics.params.len() {
                0 => quote! { #ident },
                _ => quote! { #ident::#gen_type },
            };

            let forward = match recv {
                Some(val) => match val.kind {
                    ReceiverKind::Reference(_, _, mutability) => match mutability {
                        Some(_) => quote! { self.forward_mut().#func(#(#args_expr),*) },
                        None => quote! { self.forward_ref().#func(#(#args_expr),*) },
                    },
                    _ => quote! { self.forward().#func(#(#args_expr),*) },
                },
                None => quote! { <#ty_ctx>::#func(#(#args_expr),*) },
            };

            let expr = match FwdDeclAlter::from_attrs(attrs)? {
                FwdDeclAlter::Default => quote! { #forward },
                FwdDeclAlter::AsInto => quote! { #forward.into() },
                FwdDeclAlter::AsSelf => quote! { #forward; self },
                FwdDeclAlter::AsExpr(expr) => quote! { (#expr)(#forward) },
                FwdDeclAlter::AsMap(expr) => quote! { #forward.map(#expr) },
            };

            let attrs = attrs.iter().filter(|attr| !attr.path().is_ident("inline"));

            let recv = match recv {
                Some(val) => quote! { #val, },
                None => quote! {},
            };

            Ok(quote! {
                #[allow(unused_mut)]
                #[inline]
                #(#attrs)*
                #constness #asyncness #safety #abi fn #ident #gen_impl (#recv #(#args),*) #output #gen_where {
                    #expr
                }
            })
        }

        let fwds = decl
            .item
            .items
            .iter()
            .filter_map(|item| match item {
                TraitItem::Fn(val) => Some(_impl(val, ctx).map(|res| (res, val.default.is_some()))),
                _ => None,
            })
            .collect::<Result<Vec<(TokenStream, bool)>>>()?;

        Ok((
            fwds.iter().cloned().map(|(stream, _)| stream).collect(),
            fwds.iter()
                .filter(|(_, default)| !default)
                .cloned()
                .map(|(stream, _)| stream)
                .collect(),
        ))
    }

    fn from_decl_any(decl: &FwdDecl, ctx: &FwdDeclCtx) -> (Vec<TokenStream>, Vec<TokenStream>) {
        fn _impl(item: &TraitItemFn, _: &FwdDeclCtx) -> TokenStream {
            let attrs = &item.attrs;
            let sig = &item.sig;

            let constness = &sig.constness;
            let asyncness = &sig.asyncness;
            let safety = &sig.safety;
            let abi = &sig.abi;
            let ident = &sig.ident;
            let generics = &sig.generics;
            let inputs = &sig.inputs;
            let output = &sig.output;

            let (gen_impl, gen_type, gen_where) = generics.split_for_impl();

            let recv = inputs.iter().find_map(|arg| match arg {
                FnArg::Receiver(val) => Some(val),
                FnArg::Typed(_) => None,
            });

            let inputs = inputs
                .iter()
                .filter_map(|arg| match arg {
                    FnArg::Receiver(_) => None,
                    FnArg::Typed(val) => Some(val),
                })
                .enumerate();

            let args = inputs.clone().map(|(idx, val)| {
                let ident = format_ident!("arg{}", idx);

                let attrs = &val.attrs;
                let ty = &val.ty;

                quote! { #(#attrs)* #ident: #ty }
            });

            let args_expr = inputs.clone().map(|(idx, _)| {
                let ident = format_ident!("arg{}", idx);

                quote! { #ident }
            });

            let attrs = attrs.iter().filter(|attr| !attr.path().is_ident("inline"));

            let recv_ = match recv {
                Some(val) => quote! { #val, },
                None => quote! {},
            };

            let recv_expr = match recv {
                Some(_) => quote! { self, },
                None => quote! {},
            };

            let func = match generics.params.len() {
                0 => quote! { #ident },
                _ => quote! { #ident::#gen_type },
            };

            quote! {
                #[inline]
                #(#attrs)*
                #constness #asyncness #safety #abi fn #ident #gen_impl (#recv_ #(#args),*) #output #gen_where {
                    Any::#func(#recv_expr #(#args_expr),*)
                }
            }
        }

        let fwds = decl.item.items.iter().filter_map(|item| match item {
            TraitItem::Fn(val) => Some((_impl(val, ctx), val.default.is_some())),
            _ => None,
        });

        (
            fwds.clone().map(|(stream, _)| stream).collect(),
            fwds.clone().filter(|(_, default)| !default).map(|(stream, _)| stream).collect(),
        )
    }
}

impl FwdDeclArgExpr {
    fn from_arg(arg: FwdDeclArg) -> Result<Self> {
        let FwdDeclArg { expr, ty, kind } = arg;

        match ty {
            Type::Path(val) => {
                if val.path.segments.last().is_some_and(|seg| seg.ident == "Self") {
                    return Ok(match kind {
                        FwdDeclArgKind::Raw => Self::Alt(quote! { #expr.forward() }),
                        FwdDeclArgKind::Ref => Self::Alt(quote! { #expr.forward_ref() }),
                        FwdDeclArgKind::Mut => Self::Alt(quote! { #expr.forward_mut() }),
                    });
                }

                if val.path.segments.first().is_some_and(|seg| seg.ident == "Self") {
                    return Ok(Self::Alt(quote! { #expr.into() }));
                }

                Ok(Self::Raw(expr))
            },
            Type::Array(val) => match Self::from_arg(FwdDeclArg { expr, ty: &val.elem, kind })? {
                Self::Raw(val) => Ok(Self::Raw(val)),
                Self::Alt(val) => Err(Error::new_spanned(
                    val,
                    "Failed to forward argument, alternating in array is unsupported",
                )),
            },
            Type::Slice(val) => match Self::from_arg(FwdDeclArg { expr, ty: &val.elem, kind })? {
                Self::Raw(val) => Ok(Self::Raw(val)),
                Self::Alt(val) => Err(Error::new_spanned(
                    val,
                    "Failed to forward argument, alternating in slice is unsupported",
                )),
            },
            Type::Tuple(val) => {
                let args = val
                    .elems
                    .iter()
                    .enumerate()
                    .map(|(idx, elem)| FwdDeclArg {
                        expr: quote! { #expr.#idx },
                        ty: elem,
                        kind,
                    })
                    .map(Self::from_arg)
                    .collect::<Result<Vec<Self>>>()?;

                if args.iter().all(|arg| match arg {
                    Self::Raw(_) => true,
                    Self::Alt(_) => false,
                }) {
                    return Ok(Self::Raw(expr));
                }

                let args = args.iter().map(|arg| match arg {
                    Self::Raw(val) => quote! { #val },
                    Self::Alt(val) => quote! { #val },
                });

                Ok(Self::Alt(quote! { #(#args),* }))
            },
            Type::Group(val) => Self::from_arg(FwdDeclArg { expr, ty: &val.elem, kind }),
            Type::Paren(val) => Self::from_arg(FwdDeclArg { expr, ty: &val.elem, kind }),
            Type::Ptr(val) => Self::from_arg(match val.mutability {
                PointerMutability::Mut(_) => FwdDeclArg {
                    expr,
                    ty: &val.elem,
                    kind: FwdDeclArgKind::Mut,
                },
                PointerMutability::Const(_) => FwdDeclArg {
                    expr,
                    ty: &val.elem,
                    kind: FwdDeclArgKind::Ref,
                },
            }),
            Type::Reference(val) => Self::from_arg(match val.mutability {
                Some(_) => FwdDeclArg {
                    expr,
                    ty: &val.elem,
                    kind: FwdDeclArgKind::Mut,
                },
                None => FwdDeclArg {
                    expr,
                    ty: &val.elem,
                    kind: FwdDeclArgKind::Ref,
                },
            }),
            Type::Never(val) => Err(Error::new_spanned(val, "Failed to forward argument, never type is unsupported")),
            Type::Macro(val) => Err(Error::new_spanned(val, "Failed to forward argument, macro type is unsupported")),
            Type::FnPtr(_) => Ok(Self::Raw(expr)),
            Type::ImplTrait(_) => Ok(Self::Raw(expr)),
            Type::TraitObject(_) => Ok(Self::Raw(expr)),
            Type::Verbatim(val) => Err(Error::new_spanned(val, "Failed to forward argument, verbatim was found")),
            ty => Err(Error::new_spanned(ty, "Failed to forward argument, unknown type was found")),
        }
    }
}
