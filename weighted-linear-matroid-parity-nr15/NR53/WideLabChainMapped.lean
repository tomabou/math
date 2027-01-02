import NR53.WideLabMasksReader
import NR53.WideLabSessionSteady
import NR53.FlipInput
import NR53.WideLabQuireFlat
import NR53.PeelTraverse

/-! Each unbroken consecutive pair in the output originates from two consecutive slots in a single input block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Strip} {u : Mem ℕ} {δ : ℝ}

theorem Within.next (v : Within a n r p) (h : k < a.plan.1)
    (q : pt a.plan k ≤ o) (j : o < tip a.plan k) :
    (∃ t, t+1 < a.upper.count ∧ a.upper.boundary t = false ∧
      a.route.origin o = t ∧ a.route.origin (o+1) = t+1) ∨
    (∃ t, t+1 < a.lower.count ∧ a.lower.boundary t = false ∧
      a.route.origin o = a.upper.count+t ∧ a.route.origin (o+1) = a.upper.count+(t+1)) := by
  have y : o < a.route.total := j.trans (v.sorted.blocks.room h)
  have b : edgeBit a.route a.upper a.lower o = false := Pack.within h q j
  rw [edgeBit,tab_in _ _ y] at b
  obtain ⟨i,g⟩ := v.route.fromAt o y
  have m := v.route.next _ i b
  have z := (v.route.toAt _ m.1).2
  rw [m.2,g] at z
  rw [v.route.length] at i
  rw [priorBit] at b
  split at b
  next e =>
    have f := boundary_last v.high
    exact .inl ⟨_,lt_of_le_of_ne e (fun r => Bool.false_ne_true (b.symm.trans (f _ r))),b,rfl,z⟩
  next e =>
    have f := boundary_last v.low
    refine .inr ⟨_,lt_of_le_of_ne (by omega) (fun r => Bool.false_ne_true (b.symm.trans (f _ r))),
      b,?_,?_⟩ <;> omega

/-! Global pivot reuse follows from local adjacency and the three necessary tests on each pair of records. -/
def Group (m : ℕ) (f : Mem Bool) := {i : Fin m | f i.val = true}

theorem many_at {s : Script} (e : (2:ℕ) < (Group m (masks s.1 o)).ncard) :
    many m (s.action o) = true := by
  let f := masks s.1 o
  have u := Fintype.card_congr (Flip.ident (enumerate_spec f m)
    (P:=fun i => i ∈ Group m f) (fun _ => Iff.rfl))
  rw [Fintype.card_fin] at u
  change decide (2 < (enumerate f m).1) = true
  apply decide_eq_true
  rw [u]
  rw [Set.ncard_eq_toFinset_card] at e
  simpa [f,Set.toFinset_card] using e

def GoodPair (χ : Fin m → ℤ) (g₀ : Mem ℤ) (o : ℕ)
    (f g : Mem Bool) : Prop :=
  2 < (Group m f).ncard ∧ g₀ o = g₀ (o+1) ∧
    ∀ i : Fin m, g i.val = true → χ i = 1 → f i.val = true

theorem Within.read (v₀ : Within a n r p) (d : o < a.count)
    (h : i < a.span) :
    masks (sheet a a.plan) o i = a.bit o i := by
  obtain ⟨k,t,f,h₀⟩ := v₀.sorted.blocks.inside d
  rw [v₀.sorted.bit t f h₀,tab_in _ _ h]

/-! Both kinds of consecutive pair pass the replay tests on their true active coordinates. -/
theorem GoodPair.shift {f₀ g f' g' : Mem Bool} (h : GoodPair χ g₀ o f₀ g)
    (w : ∀ i < m, f₀ i = f' i) (z : ∀ i < m, g i = g' i) :
    GoodPair χ g₀ o f' g' := by
  have e : Group m f₀ = Group m f' := Set.ext (fun i => by simp [Group,w i.val i.isLt])
  exact ⟨e ▸ h.1,h.2.1,fun i b d => (w _ i.isLt).symm.trans
    (h.2.2 i ((z _ i.isLt).trans b) d)⟩

def Accept (a : Raw) (χ : Fin m → ℤ) (g₀ : Mem ℤ) : Prop :=
  (∀ t, t+1 < a.upper.count → a.upper.boundary t = false →
    GoodPair χ g₀ (a.route.dest t) (a.upper.mask t) (a.upper.mask (t+1))) ∧
  (∀ t, t+1 < a.lower.count → a.lower.boundary t = false →
    GoodPair χ g₀ (a.route.dest (a.upper.count+t))
      (a.lower.mask t ∘ a.old) (a.lower.mask (t+1) ∘ a.old))

theorem Within.regular (v : Within a n r p) (sz : m = a.span) (eq : s.1 = sheet a a.plan)
    (u : Accept a χ g₀) : Script.Regular s χ g₀ := by
  have pl : s.cuts = a.plan := congrArg Sheet.plan eq
  have pair (k) (h : k < s.cuts.1) (o) (l : pt s.cuts k ≤ o) (z : o < tip s.cuts k) :
      GoodPair χ g₀ o (masks s.1 o) (masks s.1 (o+1)) := by
    rw [pl] at h l z
    have j : o+1 < a.count := lt_of_le_of_lt z (v.sorted.blocks.room h)
    have i := Nat.lt_of_succ_lt j
    have y := (v.route.fromAt o i).2
    rw [eq]
    rcases v.next h l z with ⟨t,t₀,b,q,r⟩|⟨t,t₀,b,q,r⟩
    · have g := u.1 t t₀ b
      rw [q] at y
      rw [y] at g
      apply g.shift <;> intro j₀ w
      · rw [v.read i (w.trans_eq sz),read_high v.route q (Nat.lt_of_succ_lt t₀)]
      rw [v.read j (w.trans_eq sz),read_high v.route r t₀]
    have g := u.2 t t₀ b
    rw [q] at y
    rw [y] at g
    apply g.shift <;> intro j₀ w
    · rw [v.read i (w.trans_eq sz),read_low v.route q]
      rfl
    rw [v.read j (w.trans_eq sz),read_low v.route r]
    rfl
  exact ⟨fun k h o l z => many_at (pair k h o l z).1,
    fun k h o l z => (pair k h o l z).2.1,fun k h o l z => (pair k h o l z).2.2⟩

/-! A support in a true lower record loses no axes under the current embedding. -/
section
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}

section
open Spin.Fold

theorem size_of_pair (h : ¬Tiny A) (b : A.Nonempty)
    (r₀ : A ⊆ Set.range e) : 2 < (e ⁻¹' A).ncard := by
  obtain ⟨i,t⟩ := b
  obtain ⟨j,v,n⟩ : ∃ j ∈ A, j ≠ i := by
    by_contra! u
    apply h
    refine ⟨i,i,Set.ext (fun j => ?_)⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_self]
    exact ⟨u j,by rintro rfl;exact t⟩
  obtain ⟨k,w,y,z⟩ : ∃ k ∈ A, k ≠ i ∧ k ≠ j := by
    by_contra! u
    apply h
    refine ⟨i,j,Set.ext (fun k => ?_)⟩
    exact ⟨fun g => or_iff_not_imp_left.mpr (u k g),by rintro (rfl|rfl) <;> assumption⟩
  rw [Set.two_lt_ncard_iff]
  obtain ⟨i,rfl⟩ := r₀ t
  obtain ⟨j,rfl⟩ := r₀ v
  obtain ⟨k,rfl⟩ := r₀ w
  exact ⟨k,j,i,w,v,t,fun h => z (congrArg _ h),fun h => y (congrArg _ h),fun h => n (congrArg _ h)⟩

end

/-! Within an unbroken interval all monitored axes have the same membership, including after transport. -/
def Watch (μ : Strip) (i : ℕ) := ∃ k < μ.watch.1, μ.watch.2 k = i

structure Adjacent (μ : Strip) (o : ℕ) : Prop where
  next : o+1 < μ.count
  openAt : μ.boundary o = false

theorem Adjacent.mark (h : Adjacent μ o) (t : Watch μ i) :
    μ.mask o i = μ.mask (o+1) i := by
  obtain ⟨k,b,rfl⟩ := t
  exact ((μ.inside (Nat.lt_of_succ_lt h.next)).mp h.openAt).2 ⟨k,b⟩

theorem Adjacent.free (h : Adjacent μ o) : μ.endBit o = false :=
  ((μ.inside (Nat.lt_of_succ_lt h.next)).mp h.openAt).1

theorem Adjacent.key (h : Adjacent μ o) (v : Strata μ n r) :
    μ.key o = μ.key (o+1) := v.eqKey _ h.next h.free

theorem Adjacent.group (h : Adjacent μ o) (eg : ∀ i : Fin m, u i.val = (e i).val)
    (w : ∀ i ∈ Δ, Watch μ (e i).val) :
    ∃ Z : List (Fin m), Z.Nodup ∧ Exactly Δ (Group m (μ.mask o ∘ u)) Z ∧
      Exactly Δ (Group m (μ.mask (o+1) ∘ u)) Z := by
  let z := (Group m (μ.mask o ∘ u) ∩ Δ).toFinset
  have j (i) : i ∈ z.toList ↔ i ∈ Group m (μ.mask o ∘ u) ∧ i ∈ Δ :=
    Finset.mem_toList.trans Set.mem_toFinset
  refine ⟨z.toList,z.nodup_toList,j,fun i => ?_⟩
  by_cases d : i ∈ Δ
  · rw [j i]
    simp only [Group,Set.mem_ofPred_eq,Function.comp_apply,eg,h.mark (w i d)]
  simp [j,d]

/-! The current mask is a literal restriction, so its size remains greater than two. -/
theorem map_group (eg : ∀ i : Fin m, u i.val = (e i).val) :
    Group m (μ.mask o ∘ u) = e ⁻¹' Group n (μ.mask o) :=
  Set.ext (fun i => by simp [Group,eg])

theorem keyed (v : Strata μ n r) (h : Adjacent μ o) :
    (Group n (μ.mask o)).Nonempty := by
  obtain ⟨i,u,y⟩ := v.active o h.next h.free
  exact ⟨⟨i,u.trans_le v.rows⟩,y⟩

theorem wide_of (p₀ : Pegged μ ω) (q : Branched.Reduce.Peel.Wide n ω)
    (d : o < μ.count) : ¬Spin.Fold.Tiny (Group n (μ.mask o)) := by
  rw [p₀.count] at d
  rw [Strip.mask,p₀.flags]
  exact q _ d

theorem wide_here (v : Strata μ n r) (h : Adjacent μ o)
    (p₀ : Pegged μ ω) (q : Branched.Reduce.Peel.Wide n ω) :
    2 < (Group n (μ.mask o)).ncard :=
  size_of_pair (e:=Function.Embedding.refl _) (wide_of p₀ q (Nat.lt_of_succ_lt h.next))
    (keyed v h) (fun i _ => ⟨i,rfl⟩)

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
