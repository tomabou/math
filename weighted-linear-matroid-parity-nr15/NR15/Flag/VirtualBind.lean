import NR15.Flag.VirtualShift
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Queue
variable {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin n)} {jv : V → Fin n} {door wt bot key : V → ℕ}
  {top : ℕ → ℕ} {time : V → ℤ} {g : V} {S : Finset V}
  {η : Archive F (Fin n)} {ν : Replace.Packet F}

def bead (q : Fin n → ℕ) (jv : V → Fin n) (g : V) :=
  if q (jv g) = 0 then 0 else 1

structure Script (q : Fin n → ℕ) (Γ : V → Spin.Structure (Fin n)) (jv : V → Fin n)
    (top : ℕ → ℕ) (bot : V → ℕ) (π₁ : Fin n → ℤ) (κ η : Archive F (Fin n)) :
    Prop where
  stay : ∀ k < κ.count, top k < η.count ∧ η.flags (top k) = κ.flags k ∧
    η.col (top k) = κ.col k
  pin : ∀ g, 0 < q (jv g) →
    η.Known (bot g) (Γ g).zone π₁ π₁ π₁ (q (jv g)) (jv g) (axis F (jv g))
      (LinearEquiv.refl F (Ext F (Fin n → F)))
  index : ∀ i, (η.axes i).val = (κ.axes i).val

theorem Script.retain (t : Script q Γ jv top bot π₁ κ η)
    {L : Set (Fin n)} {v : Fin n → F}
    (e : κ.Known o L π p s l j v A) :
    η.Known (top o) L π₁ p s l j v A := by
  obtain ⟨b,f,g⟩ := t.stay _ e.valid
  refine ⟨b,?_,by rw [f,e.time],by rw [f,e.base],by rw [f,e.pin,t.index j],g.trans e.row⟩
  intro i
  rw [Archive.zone,t.index i,f]
  exact e.area i

theorem Script.new (t : Script q Γ jv top bot π₁ κ η)
    (a : α.zone = (Γ g).zone)
    (p₀ : q (jv g) = r) (j₀ : jv g = j) (v : π₁ j = p j)
    (h : 0 < r) :
    η.Known (bot g) α.zone π₁ p s r j (axis F j) (LinearEquiv.refl F (Ext F (Fin n → F))) := by
  subst j
  rw [a]
  have u := t.pin g (by omega)
  refine ⟨u.valid,u.area,u.time.trans (by rw [p₀]),u.base.trans v,u.pin,u.row⟩

theorem layout_size (u : Queue.Plan (bead q jv) Γ top bot time o k c t S)
    (h : ∀ g, jv g ∈ (Γ g).zone) (e : Room q r c) : (place r c).nodes = t := by
  induction u generalizing r with
  | real => rfl
  | @cut _ _ α l g a _ _ =>
    have x := e.2 (jv g) (by rw [a];exact h g)
    rw [place,bead,x]
    split <;> rfl
  | merge _ _ _ i j => rw [place,Upper.nodes,i e.1,j e.2]
  | rise _ _ i => rw [place,Upper.nodes,i e]

theorem bind (t₀ : Script q Γ jv top bot π₁ κ η)
    (h : ∀ g, jv g ∈ (Γ g).zone)
    (u : Queue.Plan (bead q jv) Γ top bot time o k c t S)
    (v : Upper.Kept κ.Known b o c ρ π p s Q A)
    (e : Room q r c) (w : Strong c) (z : Shift q c ρ π π₁)
    (m : ∀ g, jv g ∈ c.hidden → ρ (jv g) = jv g) :
    Upper.Kept η.Known b k (place r c) ρ π₁ p s Q A := by
  induction v generalizing r k t S with
  | real a =>
    exact .real (reposition a w fun i v => z.real i v (fun h => h))
  | @cut o α ρ π p s l j pos pin names f odd =>
    cases u with
    | @cut _ _ _ _ g a k₁ t =>
      have m₀ : jv g ∈ α.zone := a.symm ▸ h g
      have jr := (m g m₀).symm.trans (names _ m₀)
      have q₀ := e.2 _ m₀
      have fx := z.adjusted e names f
      rw [place]
      split
      · next y =>
          rw [y] at fx
          refine .cut pos pin names ?_ odd
          intro i w
          simpa [stretch] using fx i w
      next p₀ =>
        refine virtual_rise (by omega) e.1 pin names fx odd ?_
        rw [← k₁]
        exact t₀.new a q₀ jr (fx j pin) (by omega)
  | @merge o c d ρ π p s _ _ _ _ a g sep x y =>
    cases u with
    | merge uc ud _ =>
      rw [place]
      refine .merge (x uc e.1 w.1 (z.left sep) fun g a => m g (.inl a)) ?_ ?_
      · rw [layout_size uc h e.1]
        exact y ud e.2 w.2 (z.right sep) fun g a => m g (.inr a)
      rw [zone,zone]
      exact sep
  | @raise o c ρ π p s _ _ l j v h₀ _ q₀ pos held allow legal off cross small bound all entry x =>
    cases u with
    | rise uc time =>
      rw [place]
      have d := x uc e w.1 ⟨z.cut,z.real⟩ m
      refine .raise d pos ?_ allow legal ?_ ?_ ?_ bound ?_ ?_
      · rwa [zone]
      · rwa [zone]
      · exact fun i j h => cross i j ((together _ _ _ _).mp h)
      · rwa [zone]
      · rw [zone];exact all
      rw [layout_size uc h e,← time,zone]
      exact t₀.retain entry
  | adjust _ odd f x =>
    refine .adjust (x u e w (z.change fun i a => ⟨(f i a).1,(f i a).2.2.2⟩) ?_) odd ?_
    · intro g a
      exact (f _ (Upper.hidden_subset _ a)).2.2.2.trans (m g a)
    rw [zone]
    exact fun i a => ⟨rfl,(f i a).2⟩

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

