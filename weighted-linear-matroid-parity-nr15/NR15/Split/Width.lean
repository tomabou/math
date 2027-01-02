import NR15.Split.Loaded

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


abbrev DataAt (h : Pitch) (i : ℕ) (g : Part F n) (c : Upper (Fin n)) (U : Finset ℕ) :=
  Lens.SplitKit n h.N h.H h.a h.b (h.width (i+1)) c g.shape U
    g.owner g.fees g.endFee g.offer g.op (focus h i g.z) (scale h i) g.cuts g.index

local notation "fo" => focus h i g.z
local notation "sc" => scale h i
local notation "col" => Lens.tone (fo) n
local notation "hotTape" => Lens.activeTape (fo) (sc)
local notation "cs" => Lens.coldStart (fo) (sc) g.shape U
local notation "frozenTape" => Lens.coldTape (fo) (sc)
local notation "initial" => Binder.initial (Prod.snd (Prod.snd (Lens.dressAt (fo) (sc) g.z))) F
local notation "startFee" => (fun j : Fin n => Lens.assign (fo) (sc) g.z.fee j.val)

theorem Chosen.pattern (z : Chosen h i g c U)
    (v : Part.Prepared g h.N h.H h.a h.b M) :
    Choice (Rule h i (col) g.shape.hidden) (h.height i,1) 0 c g.shape U := by
  have p := z.freeze
  have eq : Lens.selected (fo) (sc) n = Rule h i (col) g.shape.hidden := by
    funext L
    unfold Lens.selected
    simp only [Rule,focus,Lens.protectedRows,v.ok.virtual]
    rfl
  rw [eq] at p
  exact p

theorem Chosen.anchored (z : Chosen h i g c U)
    (v : Part.Prepared g h.N h.H h.a h.b M) (ρ : Fin n → Fin n) :
    Weave.Anchored h.N h.H h.a c ρ (col) := by
  intro l α w j q
  have m := held_of_choice (ρ:=ρ) (Chosen.pattern z v) w _ q
  have e : h.a + 1 ≤ h.near i - 2 + 1 := by unfold Pitch.near;omega
  exact lt_of_le_of_lt (Int.ofNat_le.mpr (Nat.mul_le_mul_left h.N e)) m

theorem Chosen.depth (z : Chosen h i g c U)
    (v : Part.Prepared g h.N h.H h.a h.b M) (kit : DataAt h i g c U)
    (hi : i ≤ h.d) (ht : h.height i ≤ h.width i * h.width i)
    {Q : FamilyOut F (Fin n)} {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (q : Upper.Kept (orderTag n (hotTape)).Known true 0 c ρ π g.endFee (signs (col)) Q A₁) :
    Slice.Depth n (hotTape) (Weave.marked h.N h.H h.b (col) (hotTape))
      (h.width i * h.width i) := by
  have p := Chosen.pattern z v
  have e := (Weave.expose z.freeze.canonical.filling kit.strong).1.ripe
  have r : NR15.Blank.Ok (hotTape) (col) c := by
    refine ⟨e,z.length,⟨_,_,_,_,_,_,q,Branched.sign_odd _⟩,?_⟩
    exact fun _ a₀ => (kit.compactHot.live a₀).2
  have l := NR15.Blank.fresh_low p r rfl Rule.up q.clean.build.separate (Rule.big hi)
  have b₀ : h.far i+1 ≤ h.b := by have := h.sizes hi;omega
  have len := z.length
  have pos : ∀ k < (hotTape).1, 0 < ((hotTape).2.1.2 k).2.2.2.1 := by
    intro k m
    exact Lens.kept_positive (z:=((n,(0,1),0,fun _ => false),(hotTape),fun _ => false))
      q e (Nat.zero_le _) (by rw [zero_add,←len];exact m)
  exact fun j => (l.marked pos b₀ j).trans ht


end NR15.Stairs
