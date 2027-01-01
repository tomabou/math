import FastLDMI.Global.Manual.Crown

/-! # Compiling the whole forest -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


theorem leaf_bound (h : h ∈ C) (N R : ℕ) : 41 ≤ time N R C := by
  have p := card_pos.mpr (show C.Nonempty from ⟨_,h⟩)
  have x : 1 ≤ 2*C.card-1 := by omega
  exact (show 41 ≤ rate N R by unfold rate;omega).trans (Nat.le_mul_of_pos_right _ x)

theorem route_ok (v : Axis V) (ω : Axis W) (sw : Stock γ d)
    (u : ℕ) (r : Real P (inside C) h q M t) :
    (route v ω d u C h q t).Ensures
      (Outline v γ d u ⟨C,h,q,t⟩) (time v.len ω.len C) := by
  induction t generalizing u C h q M with
  | point =>
    cases r with
    | point p =>
      have e : C = {h} := Finset.ext fun i => (p.singleton i).trans mem_singleton.symm
      have n : C.card = 1 := by simp [e]
      constructor
      · rw [route,bind_val,stamp_val]
        have t₀ := Outline.point (K:=K) (v:=v) (d:=d) (u:=u) (γ:=γ) (q:=q) e
        unfold leaf at t₀;rw [n] at t₀
        exact t₀
      simp only [route,bind_time,ref_time,stamp_time]
      exact (show 2+35 ≤ 41 by decide).trans (leaf_bound (by simp [e] : h ∈ C) _ _)
  | pair F J =>
    cases r with
    | pair p =>
      have e : C = {h,P.mate h} := by ext i;simpa only [mem_insert,mem_singleton] using p.two i
      have n : C.card = 2 := by simp [e,p.ne]
      have g : h ∈ C := by simp [e]
      constructor
      · rw [route]
        simp only [bind_val,stamp_val]
        have t₀ := Outline.pair (v:=v) (d:=d) (u:=u) (γ:=γ) (q:=q) (F:=F) (J:=J) n g
        unfold leaf at t₀;rw [n] at t₀
        exact t₀
      simp only [route,bind_time,ref_time,stamp_time]
      exact leaf_bound g _ _
  | fork l φ x a ih =>
    cases r with
    | fork t₀ g =>
      let k : ℕ → Children V W K := fun t i D => do
        let _ ← Pulse.read a i
        route v ω d t D i x.q (a i)
      have b : Valid v γ d (Depot.level C) ω.len C x.m x.q a (k (Depot.level C)) := by
        intro i z
        exact after_time (le_refl 3) (ih i _ (child_real g z))
      rw [route]
      apply Ensures.mono
      · apply local_read; apply local_read; apply local_read; apply local_read; apply local_read
        apply (start_ok v ω sw t₀).then_do
        intro p p₀
        exact crown_ok u t₀.center (split_of t₀) p₀ b
      have := branch_le v.len ω.len (split_of t₀)
      omega

theorem execute_ok (v : Axis V) (ω : Axis W) (sw : Stock γ d) {x : Store V K}
    (r : Forest P (inside C) x L) :
    (execute v ω d C x).Ensures
      (Whole v γ d C x) (rate v.len ω.len*(2*C.card+1)) := by
  let k : Children V W K := fun i D => do
    let y ← Pulse.read x.nodes i
    route v ω d 0 D i x.q y
  have b : Valid v γ d 0 ω.len C x.m x.q x.nodes k := by
    intro i z
    exact Pulse.fixed rfl (le_refl 3) (route_ok v ω sw 0 (child_real r.stored z))
  have t := children_ok v C x.m
  constructor
  · simp only [execute,bind_val,ref_val,scan_val]
    exact ⟨_,_,t.1,fun i z => (b i z).1,rfl⟩
  have y := b.time_le t.1
  have j := t.2
  have a := work_le v.len ω.len (partition r.toSurface)
  simp only [execute,bind_time,ref_time,ref_val]
  unfold k at y
  omega

end
end FastLDMI.Global.Manual
