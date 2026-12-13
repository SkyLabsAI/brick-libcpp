(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Set Default Goal Selector "!".

Require Import skylabs.auto.cpp.proof.
Require Import skylabs.brick.libstdcpp.immintrin.inc_immintrin_cpp.
Require Import skylabs.brick.libstdcpp.immintrin.spec.

#[local] Set Primitive Projections.
#[local] Open Scope cQp_scope.

(** * Verified [<immintrin.h>] AVX2 Bitwise Wrapper Proofs

    Proves [_mm256_and_si256], [_mm256_andnot_si256], [_mm256_or_si256], and
    [_mm256_xor_si256] directly against Clang's [<immintrin.h>] inline C++
    definitions in [inc_immintrin_cpp.source], using BRiCk's vector bitwise
    operator rules ([eval_vector_and], [eval_vector_bnot], [eval_vector_or],
    [eval_vector_xor]) and [wp_operand_cast_bitcast] (zero admits). *)

Section with_cpp.
  Context `{Σ : cpp_logic, Hmod : source ⊧ σ}.

  #[local] Abbreviation Tv4du := (Tvector Tulonglong 4).

  #[local] Lemma vec256_has_type_prop_v4du (bs : list N) :
    vec256_wf bs ->
    has_type_prop (σ:=σ) (Vvec bs) Tv4du.
  Proof.
    intros [Hlen Hbounds].
    apply has_vector_type; [lia | rewrite Hlen; reflexivity | exact Hbounds].
  Qed.

  #[local] Lemma vec256_bnot_wf (a : list N) :
    vec256_wf a ->
    vec256_wf ((fun b => N.lxor b 255%N) <$> a).
  Proof.
    intros [Hlen Hbounds]. split.
    - rewrite length_fmap. exact Hlen.
    - apply Forall_fmap. eapply Forall_impl; [exact Hbounds |].
      intros x Hx.
      apply (N_bitwise_lt_256 N.lxor x 255); [| exact Hx | lia].
      intros k. rewrite N.lxor_spec.
      destruct (N.testbit x k), (N.testbit 255 k); cbn; tauto.
  Qed.

  #[local] Lemma zip_with_land_bnot_eq (a b : list N) :
    zip_with N.land ((fun x => N.lxor x 255%N) <$> a) b = avx2_andnot_si256 a b.
  Proof.
    unfold avx2_andnot_si256.
    induction a as [|x xs IH] in b |- *; destruct b as [|y ys]; cbn; [reflexivity..|].
    f_equal. exact (IH ys).
  Qed.

  #[local] Lemma wp_eval_binop_pure_intro bo t1 t2 t' a b c P :
    eval_binop_pure (σ:=σ) source bo t1 t2 t' a b c ->
    P c |-- operators.wp_eval_binop source bo t1 t2 t' a b P.
  Proof.
    intros Heval.
    rewrite operators.wp_eval_binop.unlock /eval_binop.
    iIntros "HP _ _". iExists c. iSplit; [| iExact "HP"].
    iSplit; [iLeft; iPureIntro; exact Heval | done].
  Qed.

  #[local] Lemma wp_eval_unop_pure_intro uo t t' a b P :
    eval_unop (σ:=σ) source uo t t' a b ->
    P b |-- operators.wp_eval_unop source uo t t' a P.
  Proof.
    intros Heval.
    rewrite operators.wp_eval_unop.unlock.
    iIntros "HP _". iExists b. iSplit; [iPureIntro; exact Heval | iExact "HP"].
  Qed.

  #[local] Hint Resolve vec256_has_type_prop_v4du : pure sl_opacity has_type_prop.

  Theorem mm256_and_si256_ok :
    verify[source] mm256_and_si256_spec.
  Proof.
    verify_spec; go.
    - iExists 1$m. by iFrame.
    - iExists 1$m. by iFrame.
    - iApply (wp_eval_binop_pure_intro _ _ _ _ _ _ (Vvec (avx2_and_si256 a b))).
      { apply (eval_vector_and source int_rank.Ilonglong Unsigned 4 a b);
          by apply vec256_has_type_prop_v4du. }
      go.
  Qed.

  Theorem mm256_or_si256_ok :
    verify[source] mm256_or_si256_spec.
  Proof.
    verify_spec; go.
    - iExists 1$m. by iFrame.
    - iExists 1$m. by iFrame.
    - iApply (wp_eval_binop_pure_intro _ _ _ _ _ _ (Vvec (avx2_or_si256 a b))).
      { apply (eval_vector_or source int_rank.Ilonglong Unsigned 4 a b);
          by apply vec256_has_type_prop_v4du. }
      go.
  Qed.

  Theorem mm256_xor_si256_ok :
    verify[source] mm256_xor_si256_spec.
  Proof.
    verify_spec; go.
    - iExists 1$m. by iFrame.
    - iExists 1$m. by iFrame.
    - iApply (wp_eval_binop_pure_intro _ _ _ _ _ _ (Vvec (avx2_xor_si256 a b))).
      { apply (eval_vector_xor source int_rank.Ilonglong Unsigned 4 a b);
          by apply vec256_has_type_prop_v4du. }
      go.
  Qed.

  Theorem mm256_andnot_si256_ok :
    verify[source] mm256_andnot_si256_spec.
  Proof.
    verify_spec; go.
    - iExists 1$m. by iFrame.
    - iApply (wp_eval_unop_pure_intro _ _ _ _ (Vvec ((fun x => N.lxor x 255%N) <$> a))).
      { apply (eval_vector_bnot source int_rank.Ilonglong Unsigned 4 a).
        by apply vec256_has_type_prop_v4du. }
      go.
      + iExists 1$m. by iFrame.
      + iApply (wp_eval_binop_pure_intro _ _ _ _ _ _ (Vvec (avx2_andnot_si256 a b))).
        { rewrite -zip_with_land_bnot_eq.
          apply (eval_vector_and source int_rank.Ilonglong Unsigned 4
                   ((fun x => N.lxor x 255%N) <$> a) b).
          - apply vec256_has_type_prop_v4du. by apply vec256_bnot_wf.
          - by apply vec256_has_type_prop_v4du. }
        go.
  Qed.

  Definition mm256_and_si256_ok_B := [LINK] mm256_and_si256_ok.
  Definition mm256_or_si256_ok_B := [LINK] mm256_or_si256_ok.
  Definition mm256_xor_si256_ok_B := [LINK] mm256_xor_si256_ok.
  Definition mm256_andnot_si256_ok_B := [LINK] mm256_andnot_si256_ok.

End with_cpp.

#[global] Hint Resolve
  mm256_and_si256_ok_B
  mm256_or_si256_ok_B
  mm256_xor_si256_ok_B
  mm256_andnot_si256_ok_B : sl_opacity.
