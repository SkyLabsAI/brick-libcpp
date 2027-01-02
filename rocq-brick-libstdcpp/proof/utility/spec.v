Require Import skylabs.auto.cpp.prelude.spec.

Require Import skylabs.brick.libstdcpp.utility.inc_utility_cpp.


#[local] Set Warnings "+sl-transparent-constants".

(* Inline any move/forward specialization. *)
#[global] Instance inline_move_spec sg arg_type :
  ShouldInlineFunction
    (Ninst (Nfunction "std::move" sg) [Atype arg_type]) := {}.

#[global] Instance inline_forward_spec sg arg_type :
  ShouldInlineFunction
    (Ninst (Nfunction "std::forward" sg) [Atype arg_type]) := {}.
