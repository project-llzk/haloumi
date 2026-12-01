//! Macros for implementing the expression traits in a Halo2 implementation.

/// Implements the required traits for supporting an expression type.
#[macro_export]
macro_rules! __impl_expression_support {
    ($($expr:ident)::+, $field:path, $selector:ty, $fixed_query:ty, $advice_query:ty, $instance_query:ty, $challenge:ty) => {
        $crate::__impl_expression_support!(@impl $($expr)::+, $field, $selector, $fixed_query, $advice_query, $instance_query, $challenge, evaluator, [ &|c| evaluator.challenge(&c), ], challenge, Self::Challenge(challenge));
    };
    ($($expr:ident)::+, $field:path, $selector:ty, $fixed_query:ty, $advice_query:ty, $instance_query:ty) => {
        $crate::__impl_expression_support!(@impl $($expr)::+, $field, $selector, $fixed_query, $advice_query, $instance_query, ::core::convert::Infallible, evaluator, [], challenge, match challenge {});
    };
    (@impl $($expr:ident)::+, $field:path, $selector:ty, $fixed_query:ty, $advice_query:ty, $instance_query:ty, $challenge:ty, $eval:ident, [$($challenge_arg:tt)*], $arg:ident, $build:expr) => {
        impl<F: $field> $crate::core::expressions::ExpressionTypes for $($expr)::+<F> {
            type Selector = $selector;
            type FixedQuery = $fixed_query;
            type AdviceQuery = $advice_query;
            type InstanceQuery = $instance_query;
            type Challenge = $challenge;
        }

        impl<F: $field> $crate::core::expressions::ExpressionInfo for $($expr)::+<F> {
            fn as_negation(&self) -> Option<&Self> {
                match self {
                    $($expr)::+::Negated(e) => Some(e.as_ref()),
                    _ => None,
                }
            }

            fn as_fixed_query(&self) -> Option<&Self::FixedQuery> {
                match self {
                    $($expr)::+::Fixed(q) => Some(q),
                    _ => None,
                }
            }
        }

        impl<F: $field> $crate::core::expressions::EvaluableExpr<F> for $($expr)::+<F> {
            fn evaluate<E: $crate::core::expressions::EvalExpression<F, Self>>(
                &self,
                $eval: &E,
            ) -> E::Output {
                self.evaluate(
                    &|f| $eval.constant(&f),
                    &|s| $eval.selector(&s),
                    &|fq| $eval.fixed(&fq),
                    &|aq| $eval.advice(&aq),
                    &|iq| $eval.instance(&iq),
                    $($challenge_arg)*
                    &|e| $eval.negated(e),
                    &|lhs, rhs| $eval.sum(lhs, rhs),
                    &|lhs, rhs| $eval.product(lhs, rhs),
                    &|lhs, rhs| $eval.scaled(lhs, &rhs),
                )
            }
        }

        impl<F: $field> $crate::core::expressions::ExprBuilder<F> for $($expr)::+<F> {
            fn constant(f: F) -> Self {
                Self::Constant(f)
            }

            fn selector(
                selector: <Self as $crate::core::expressions::ExpressionTypes>::Selector,
            ) -> Self {
                Self::Selector(selector)
            }

            fn fixed(fixed_query: Self::FixedQuery) -> Self {
                Self::Fixed(fixed_query)
            }

            fn advice(advice_query: Self::AdviceQuery) -> Self {
                Self::Advice(advice_query)
            }

            fn instance(instance_query: Self::InstanceQuery) -> Self {
                Self::Instance(instance_query)
            }

            fn challenge(
                $arg: <Self as $crate::core::expressions::ExpressionTypes>::Challenge,
            ) -> Self {
                $build
            }

            fn negated(expr: Self) -> Self {
                Self::Negated(Box::new(expr))
            }

            fn sum(lhs: Self, rhs: Self) -> Self {
                Self::Sum(Box::new(lhs), Box::new(rhs))
            }

            fn product(lhs: Self, rhs: Self) -> Self {
                Self::Product(Box::new(lhs), Box::new(rhs))
            }

            fn scaled(lhs: Self, rhs: F) -> Self {
                Self::Scaled(Box::new(lhs), rhs)
            }
        }
    };
}
