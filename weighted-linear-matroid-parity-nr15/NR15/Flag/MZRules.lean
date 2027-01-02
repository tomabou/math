import NR15.Flag.MZCounts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}

open NR15.Cedar NR53.Branched.Restitch
namespace Trace
variable (w : Trace n χ κ η e D p₀ p₁)
include w

theorem available (b : k < η.1) : ∃ i ∈ Old.area n η k, (η.2.1.2 k).1 = i.val :=
  ⟨Old.pin n η k,w.straight.pivot _ b,w.straight.addr _ b⟩

theorem top (b : t ≤ η.1) (h : Cedar.Top n η t k) : Cedar.Top n κ t k := by
  refine ⟨h.bound,?_⟩
  intro l u g
  apply Set.disjoint_left.mpr
  intro j a c
  obtain ⟨i,rfl⟩ := e.surjective j
  exact Set.disjoint_left.mp (h.end_at _ u g)
    ((w.zone ((h.bound.trans_le b).trans_eq w.count) i).mpr a)
    ((w.zone ((g.trans_le b).trans_eq w.count) i).mpr c)

theorem earlier
    (o : ∀ i j, ¬ν (e i) → ¬ν (e j) → (e i < e j ↔ i < j))
    (u : k < η.1) (h : Pine.Calm (ν ∘ e) (Old.area n η k))
    (y : Pine.Earlier n κ (Old.area n κ k) κ.1) :
    Pine.Earlier n η (Old.area n η k) η.1 := by
  intro t l m b x z d a c
  have f := b.trans_eq w.count
  have v := u.trans_eq w.count
  have l₁ := x.bound.trans_le f
  have m₁ := z.bound.trans_le f
  obtain ⟨j,g,r⟩ := y f (w.top b x) (w.top b z) d
    (fun j q => by
      obtain ⟨i,rfl⟩ := e.surjective j
      exact (w.zone v i).mp (a ((w.zone l₁ i).mpr q)))
    (fun j q => by
      obtain ⟨i,rfl⟩ := e.surjective j
      exact (w.zone v i).mp (c ((w.zone m₁ i).mpr q)))
  obtain ⟨i,rfl⟩ := e.surjective j
  have p := (w.zone l₁ i).mpr g
  refine ⟨i,p,fun j q => ?_⟩
  exact (o j i (h _ (c q)) (h _ (a p))).mp (r _ ((w.zone m₁ j).mp q))

variable {y₀ : Refill.File F}
theorem rebase (r : Weave.Rated n κ Z π) (c : y₀.tape = η)
    (b : ∀ i, e i ∈ Z → y₀.table.2 i.val = π (e i)) :
    Rebase (replica n (fun j => y₀.table.2 (e.symm j).val) κ) y₀ e := by
  let u := fun j => y₀.table.2 (e.symm j).val
  have p (i : Fin n) : (replica n u κ).table.2 i.val = u i := dite_eq_left i.isLt
  refine ⟨?_,r _ rfl ?_,fun i => (p (e i)).trans (by simp [u])⟩
  · rw [c];exact w.slots
  intro j h
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [p,show u (e i) = y₀.table.2 i.val by simp [u]]
  exact b i h

theorem preferred (r : Weave.Rated n κ Z π) :
    Preferred n η (e ⁻¹' Z) (π ∘ e) := by
  intro y c d
  exact (w.rebase r c d).priority

variable {lit' : Mem Bool}
theorem rules (r : Weave.Rated n κ Z π) (y : Bands.colors n lit' = Bands.colors n lit ∘ e)
    (o : ∀ i j, ¬ν (e i) → ¬ν (e j) → (e i < e j ↔ i < j))
    (p : ∀ k ∈ Matching.chosen n N H lo κ lit ν,
      Pine.Earlier n κ (Old.area n κ k) κ.1) :
    Matching.Rules n N H lo η lit' (π ∘ e) (ν ∘ e) := by
  constructor
  · intro k g
    have a := g.1.trans_eq w.count
    apply w.earlier o g.1 (quiet_iff.mp g.2.2)
    exact p _ ⟨a,mt (w.heavy a y _).mpr g.2.1,mt (w.flagged a).mpr g.2.2⟩
  intro k g
  have v := w.rebase (y₀:=replica n (π ∘ e) η) r rfl (fun i _ => dite_eq_left i.isLt)
  exact v.wins g.1 o (quiet_iff.mp g.2.2) (w.available g.1)

end Trace
end NR15.Flag.Macro.Migrate
