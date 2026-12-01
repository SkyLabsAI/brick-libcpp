(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.auto.cpp.prelude.proof.
Require Export skylabs.brick.libstdcpp.initializer_list.spec.

Import linearity.

(**
    Automation for <<std::initializer_list>> construction.

    [wp_init_initlist_std] and [wp_init_initlist_std_scalar] in BRiCk reduce
    [Einitlist_std] to a call of the constructor named by [std_initlist_ctor];
    these hints apply that reduction so that [go] can then use the
    constructor's specification. They live here rather than in <<auto>>
    because the constructor they land on is the one *this* package specifies
    -- which is also what lets the availability side condition discharge by
    reduction: libstdc++ declares that constructor.

    For elements of scalar type, the backing array is a potentially
    non-unique object: the program gets a fraction [q] of it, and gives [q]
    back at the end of the full-expression through
    [FreeTemps.release]. See [wp_init_initlist_std_scalar].
 *)
Section with_cpp.
  Context `{Σ : cpp_logic, σ : genv}.

  (** [cellsR ty R i vs] is [.[ ty ! i ] |-> arrayR ty R vs] with one cell
      per element, at index [i] and up (see [arrayR_cellsR]). The slice library
      locks [arrayR] (see [poison_arrayR] in <<skylabs.cpp.slice>>), but [go]
      uses each cell of a concrete list, as for an array that [wp_array_init]
      initializes element by element. [array_sliceR] does not work yet: [go]
      cannot convert the element Rep inside a slice (SkyLabsAI/auto#830). *)
  Fixpoint cellsR (ty : type) (R : val -> Rep) (i : Z) (vs : list val) : Rep :=
    match vs with
    | [] => .[ ty ! i ] |-> validR ** [| is_Some (size_of σ ty) |]
    | v :: vs =>
        .[ ty ! i ] |-> type_ptrR ty ** .[ ty ! i ] |-> R v **
        cellsR ty R (i + 1) vs
    end.

  Lemma arrayR_cellsR ty R i vs : .[ ty ! i ] |-> arrayR ty R vs -|- cellsR ty R i vs.
  Proof.
    elim: vs i => [|v vs IH] i /=.
    - by rewrite arrayR_nil _offsetR_sep _offsetR_only_provable.
    - by rewrite arrayR_cons !_offsetR_sep _offsetR_offsetR o_dot_sub IH.
  Qed.

  Lemma _at_arrayR_cellsR (p : ptr) ty R vs :
    p |-> arrayR ty R vs -|- p |-> cellsR ty R 0 vs.
  Proof.
    rewrite -arrayR_cellsR _at_offsetR.
    apply: (observe_both (is_Some (size_of σ ty))) => Hsz.
    by rewrite offset_ptr_sub_0.
  Qed.

  (** [wp_init] in another region; the section below abbreviates [wp_init tu ρ]. *)
  #[local] Abbreviation wp_init_in := wp_init (only parsing).

  Section with_resolve.
    Variables (tu : translation_unit) (ρ : region).

    #[local] Abbreviation wp_init := (wp_init tu ρ).

    (** The name of the constructor and the type <<size_t>> come from the ABI
        of [tu]. [lazy] computes them: it does not normalize the other fields
        of [tu]. *)
    Lemma wp_init_initlist_std_hint ty cls aety n (base : ptr) backing ctor size_t Q :
      ((decompose_type ty).2, drop_qualifiers (drop_reference (type_of backing)))
        =[Vm]=> (Tnamed cls, Tarray aety n) ->
      is_scalar_type aety =[Vm]=> false ->
      std_initlist_ctor_available tu cls aety =[Vm]=> true ->
      std_initlist_ctor tu.(abi) cls aety =[Lazy?]=> ctor ->
      abi.size_t_type tu.(abi) =[Lazy?]=> size_t ->
      wp_init ty base
        (Econstructor ctor
           [Ecast Carray2ptr backing; Eint (Z.of_N n) size_t] ty) Q
      |-- wp_init ty base (Einitlist_std backing ty) Q.
    Proof.
      rewrite !RedEq_eq_iff => Heq Hscalar Havail <- <-.
      case: Heq => Hcls Harr.
      rewrite -(wp_init_initlist_std tu ρ cls base (decompose_type ty).1 ty backing aety n Q).
      - (* The typing side condition holds by reduction: [decltype.of_expr]
           takes [Econstructor _ _ ty] to [ty]. *)
        cbv zeta. by rewrite only_provable_True// left_id.
      - by rewrite {1}(surjective_pairing (decompose_type ty)) Hcls.
      - exact: Harr.
      - exact: Hscalar.
      - exact: Havail.
    Qed.
    Definition wp_init_initlist_std_hint_B := [BWD] wp_init_initlist_std_hint.

    Lemma wp_init_initlist_std_scalar_hint ty cls aety n (base : ptr) es aty vc ctor size_t Q :
      ((decompose_type ty).2,
       drop_qualifiers (drop_reference
         (type_of (Ematerialize_temp (Einitlist es None aty) vc))))
        =[Vm]=> (Tnamed cls, Tarray aety n) ->
      (is_scalar_type aety, lengthN es) =[Vm]=> (true, n) ->
      std_initlist_ctor_available tu cls aety =[Vm]=> true ->
      std_initlist_ctor tu.(abi) cls aety =[Lazy?]=> ctor ->
      abi.size_t_type tu.(abi) =[Lazy?]=> size_t ->
      wp_operands tu ρ es (fun vs free =>
        Forall (p : ptr) (q : Qp),
          reference_to (Tarray (erase_qualifiers aety) n) p -*
          p |-> cellsR (erase_qualifiers aety)
                  (fun v => tptsto_fuzzyR (erase_qualifiers aety) (cQp.c q) v) 0 vs -*
          wp_init_in tu (Rbind (localname.opaque 0) p ρ) ty base
            (Econstructor ctor
               [Ecast Carray2ptr (Eopaque_ref 0 (Tref (Tarray aety n)));
                Eint (Z.of_N n) size_t] ty)
            (fun free' =>
               Q (free' >*> FreeTemps.release (Tarray (erase_qualifiers aety) n) p q
                    >*> free)%free))
      |-- wp_init ty base
            (Einitlist_std (Ematerialize_temp (Einitlist es None aty) vc) ty) Q.
    Proof.
      rewrite !RedEq_eq_iff => Heq Hscalar Havail <- <-.
      case: Heq => Hcls Harr. case: Hscalar => Hscalar Hlen.
      rewrite -(wp_init_initlist_std_scalar tu ρ cls base (decompose_type ty).1
                  ty es aty vc aety n Q).
      - (* See [wp_init_initlist_std_hint] for the typing side condition. *)
        cbv zeta. rewrite only_provable_True// left_id.
        (* The cells are the array. *)
        iIntros "wp". iApply (wp_operands_frame with "[] wp").
        iIntros (vs free) "wp %p %q #Href A". rewrite _at_arrayR_cellsR.
        iApply ("wp" with "Href A").
      - by rewrite {1}(surjective_pairing (decompose_type ty)) Hcls.
      - exact: Harr.
      - exact: Hscalar.
      - exact: Hlen.
      - exact: Havail.
    Qed.
    Definition wp_init_initlist_std_scalar_hint_B :=
      [BWD] wp_init_initlist_std_scalar_hint.
  End with_resolve.
End with_cpp.

#[export] Hint Resolve wp_init_initlist_std_hint_B | 150 : db_skylabs_wp.
#[export] Hint Resolve wp_init_initlist_std_scalar_hint_B | 149 : db_skylabs_wp.
