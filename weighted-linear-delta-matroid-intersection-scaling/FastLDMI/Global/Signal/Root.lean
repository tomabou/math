import FastLDMI.Global.Signal.Pass

/-! # Starting the analysis at a root child of a physical tight exchange -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {F : Chart T I K} {x : Bed (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
    {d : Finset I} {t : Finset T} {h : Axes T I} {X : Info (Axes T I) K}


theorem root_token (a : Surface (plant F) All x L) (b : Alt F.mat) (m : Matched F x.q)
    (d' : Ready (plant F) All x L X) (pass : F.tight t d) (i : Names x.m)
    (z : ∀ j, x.m j = i.val → (plant F).mate j ≠ j) :
    ∃ v, Token (plant F) (region All x.m i.val) i.val x.q L X (axes t d) v := by
  have ok : a.layout.allowed (cutMask (name x.m) univ) d :=
    fun j _ _ => (mem_cut _).mpr (mem_univ _)
  obtain ⟨p,_,u⟩ := ((a.models b m).real_iff pass.1.1 d).mpr ⟨ok,pass⟩
  have v := u i
  have no (j : Part (name x.m) i) := z j.val (congrArg Subtype.val j.property)
  have eq : a.layout.tables t i = Outputs (plant F) x L id i := by
    have r : (flipPrice x.q (terms I t)) ∘ (Subtype.val : Part (name x.m) i → Axes T I) =
        x.q ∘ Subtype.val := by
      funext j; exact if_neg (fun e => no _ (singles F t _ e))
    change (plant F).tile Subtype.val (flipPrice x.q (terms I t)) L =
      (plant F).tile Subtype.val x.q L
    rw [Arbor.Input.tile,Arbor.Input.tile,r]
  have support : a.layout.labels d i =
      Arms.parts (NamesAt x id) (localize id (axes t d)) i := by
    ext j
    change j ∈ cut (name x.m) i (axes ∅ d) ↔ j ∈ cut (name x.m) i (localize id (axes t d))
    rw [mem_cut,mem_cut,localize_mem,id]
    cases e : j.val with
    | inl w => exact (no j (by rw [e];rfl)).elim
    | inr w => cases w <;> simp
  have u₀ : offer a.ports (Outputs (plant F) x L id)
      (cutMask (NamesAt x id) univ) i (Arms.parts (NamesAt x id) (localize id (axes t d)) i)
      (p i) := by
    unfold Polar.Layout.arms offer at v
    rw [eq,support] at v
    exact v
  have r (i) : id (a.ports i).val = i.val := rfl
  have w := (d'.family a (Span.all _) r).valid i
  obtain ⟨v,y⟩ := Hit.exists w (by rfl) u₀
  exact ⟨_,token a (Span.all _) r v y⟩

end
end FastLDMI.Global.Signal
