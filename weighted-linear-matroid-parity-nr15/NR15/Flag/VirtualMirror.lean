import NR15.Flag.VirtualProjections
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {π π₁ τ p : Fin n → ℤ} {ρ θ : Fin n → Fin n} {χ : Fin n → Bool}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F} {f : Mem ℕ} {I : Finset ℕ}
  {m lit : Mem Bool} {i j : Fin n} {Z : Set (Fin n)} {z : Lens F} {r : Size}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR15.Cedar NR15.Vote NR15.Root.Labels
open NR15.Laurel NR53.Branched.UpperFile
variable [NeZero n] {x y : Refill.File F} {Y : Set (Fin n)} {τ₁ : Fin n → ℤ}
namespace Overlay
variable (u : Overlay n μ ν π π₁ f I)
include u
local notation "idn" => Function.Embedding.refl (Fin n)


theorem twins (x₀ : x.tape = μ) (y₀ : y.tape = ν) (h : k < μ.1) :
    NR15.Vote.Match x y (idn) k (f k) ∧
    ∀ i : Fin n, x.vectors k i.val = y.vectors (f k) i.val := by
  have q : y.flags (f k) = x.flags k := by
    change y.tape.2.1.2 _ = x.tape.2.1.2 _
    rw [x₀,y₀,u.flags k h]
  refine ⟨⟨?_,fun j _ => ⟨j,rfl⟩,fun i => by rw [q];rfl,by rw [q]⟩,?_⟩
  · intro i
    change i ∈ Old.area n y.tape (f k) ↔ i ∈ Old.area n x.tape k
    rw [x₀,y₀,u.area h]
  intro i
  change x.tape.2.2 k i.val = y.tape.2.2 (f k) i.val
  rw [x₀,y₀,u.cols k h]

theorem mirror (x₀ : x.tape = μ) (y₀ : y.tape = ν) (h : k < μ.1)
    (p : ∀ i ∈ Z, x.table.2 i.val = y.table.2 i.val)
    (d : ∀ l < ν.1, Extra f μ.1 l → Disjoint Z (Old.area n ν l)) :
    Sync x y (idn) Z k (f k) := by
  have len : x.count = μ.1 := by change x.tape.1 = _;rw [x₀]
  have nt : y.count = ν.1 := by change y.tape.1 = _;rw [y₀]
  have v (l : ℕ) (a : l ≤ ν.1) (j : ℕ) (b : j ≤ μ.1)
      (e : ∀ i < μ.1, f i < l ↔ i < j) : Sync x y (idn) Z j l := by
    induction l generalizing j with
    | zero =>
      have : j = 0 := by
        by_contra z
        have := (e 0 (by omega)).mpr (by omega)
        omega
      rw [this]
      exact Sync.start (fun _ _ z => z) p
    | succ l ih =>
      by_cases w : Extra f μ.1 l
      · have ei (t) (ht : t < μ.1) : f t < l ↔ t < j := by
          have := w t ht
          rw [← e t ht]
          omega
        apply (ih (by omega) j b ei).right (by omega)
        intro i z s
        change i ∈ Old.area n y.tape l at s
        rw [y₀] at s
        exact Set.disjoint_left.mp (d l a w) z s
      obtain ⟨i,r,rfl⟩ := origin w
      have ec : i < j := (e i r).mp (Nat.lt_succ_self _)
      have g : j = i + 1 := by
        by_contra q
        have := (e (i+1) (by omega)).mpr (by omega)
        have := u.order.asc i (i+1) (by omega) (by omega)
        omega
      subst j
      have ei (j) (hj : j < μ.1) : f j < f i ↔ j < i :=
        ⟨u.order.before hj r,fun z => u.order.asc j i z r⟩
      exact (ih (by omega) i r.le ei).step (by omega) (by omega) (u.twins x₀ y₀ r).1
  exact v _ (u.order.inside k h).le k h.le fun j t =>
    ⟨u.order.before t h,fun z => u.order.asc j k z h⟩

theorem original_wins (ok : Weave.Rated n μ Y π) (q : ∀ k < μ.1, Old.pin n μ k ∈ Old.area n μ k)
    (h : k < μ.1)
    (d : ∀ l < ν.1, Extra f μ.1 l → Disjoint (Old.area n ν (f k)) (Old.area n ν l)) :
    NR15.Cedar.Wins (replica n π₁ ν) n (f k) := by
  let x := replica n π μ
  let y := replica n π₁ ν
  have e := u.area h
  rw [e] at d
  have t := u.mirror (x:=x) (y:=y) rfl rfl h (fun i p => (valid_replica π μ i).trans
      ((u.rates i (fun j a b => Set.disjoint_left.mp (d j a b) p)).trans
        (valid_replica π₁ ν i).symm)) d
  have w : NR15.Cedar.Wins x n k := (ok x rfl (fun i _ => valid_replica _ _ _)).wins _ h
  intro j r i b a s
  obtain ⟨v,c₀⟩ := u.twins (x:=x) (y:=y) rfl rfl h
  have pin : (x.flags k).1 = j.val := (v.pin j).mpr r
  have addr : (μ.2.1.2 k).1 = j.val := pin
  have qj : j ∈ Old.area n μ k := by simpa [Old.pin,addr,j.isLt] using q _ h
  have qi : i ∈ Old.area n μ k := (v.area i).mp b
  apply (t.high qi qj).mp
  apply w j pin _ ((v.area i).mp b)
  · exact (t.price _ qi).trans (a.trans (t.price _ qj).symm)
  change x.vectors k i.val ≠ 0
  rw [c₀ i]
  exact s

theorem self_wins (h : k < ν.1) (x : Extra f μ.1 k) :
    NR15.Cedar.Wins (replica n π₁ ν) n k := by
  intro j r i _ _ c₀
  have a : i.val = (ν.2.1.2 k).1 := by
    by_contra q
    exact c₀ (u.alone k h x i.val q)
  have : i = j := Fin.ext (a.trans r)
  subst i
  exact ⟨le_rfl,fun _ => ⟨id,fun _ => le_rfl⟩⟩

end Overlay

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

