import NR15.Tier.ChStorm
import NR15.Tier.CiStorm

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc


open Spin.Fold NR15.Tier.Track Finset
namespace Record
variable {a v : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
    {test : Set (Fin n) → (Fin n → ℤ) → ((Fin n → F) →ₗ[F] (Fin n → F)) → Prop}


def shift (a : Slip F (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ a.domain then if a.center = i then a.width else -a.width else 0

def quote (π : Fin n → ℤ) : List (Slip F (Fin n)) → Fin n → ℤ
  | [] => π
  | a::xs => fun i => quote π xs i + shift a i

def op : List (Slip F (Fin n)) → ((Fin n → F) →ₗ[F] (Fin n → F))
  | [] => LinearMap.id
  | a::xs => (rebase a.center a.values).comp (op xs)

def charge (gate : Set (Fin n) → Prop) (i : Fin n) : List (Slip F (Fin n)) → ℕ
  | [] => 0
  | a::xs => charge gate i xs + if i ∈ a.domain ∧ ¬gate a.domain then a.width.toNat else 0

def present (test : Set (Fin n) → (Fin n → ℤ) → ((Fin n → F) →ₗ[F] (Fin n → F)) → Prop)
    (π : Fin n → ℤ) : List (Slip F (Fin n)) → Prop
  | [] => True
  | a::xs => test a.domain (quote π (a::xs)) (op (a::xs)) ∧ present test π xs

theorem insert (u : a.values a.center = 1)
    (seen : present test π (a::xs)) (gate : Set (Fin n) → Prop) (i : Fin n) :
    present test π (Fold.insert a xs) ∧ quote π (Fold.insert a xs) = quote π (a::xs) ∧
    op (Fold.insert a xs) = op (a::xs) ∧
    charge gate i (Fold.insert a xs) ≤ charge gate i (a::xs) := by
  cases xs with
  | nil => exact ⟨seen,rfl,rfl,le_rfl⟩
  | cons v xs =>
    rw [Fold.insert]
    split
    · rename_i h
      have e : quote π (Fold.joined a v::xs) = quote π (a::v::xs) := by
        ext j
        simp only [quote,shift,Fold.joined,h.1,h.2]
        by_cases r : j ∈ v.domain <;> by_cases z : v.center = j <;> simp [r,z] <;> omega
      have f : op (Fold.joined a v::xs) = op (a::v::xs) := by
        apply LinearMap.ext
        intro x
        simp only [op,LinearMap.comp_apply,Fold.joined,h.1]
        exact (Fold.same_map (v:=v.values) (v':=a.values) (j:=v.center) (h.1 ▸ u) _).symm
      rw [present,present] at seen
      refine ⟨?_,e,f,?_⟩
      · rw [present,e,f]
        exact ⟨h.2 ▸ seen.1,seen.2.2⟩
      simp only [charge,Fold.joined,h.2]
      by_cases x : i ∈ v.domain <;> by_cases y : gate v.domain <;> simp [x,y] ; omega
    exact ⟨seen,rfl,rfl,le_rfl⟩

theorem compressed (norm : ∀ a ∈ xs, a.values a.center = 1)
    (seen : present test π xs) (gate : Set (Fin n) → Prop) (i : Fin n) :
    present test π (Fold.fold xs) ∧ quote π (Fold.fold xs) = quote π xs ∧
    op (Fold.fold xs) = op xs ∧ charge gate i (Fold.fold xs) ≤ charge gate i xs := by
  induction xs with
  | nil => exact ⟨seen,rfl,rfl,le_rfl⟩
  | cons a xs ih =>
    rw [present] at seen
    obtain ⟨v,q,e,x⟩ := ih (fun _ h => norm _ (List.mem_cons_of_mem _ h)) seen.2
    have y : quote π (a :: Fold.fold xs) = quote π (a::xs) := by rw [quote,quote,q]
    have z : op (a :: Fold.fold xs) = op (a::xs) := by rw [op,op,e]
    have p : present test π (a :: Fold.fold xs) := by
      rw [present,y,z]
      exact ⟨seen.1,v⟩
    obtain ⟨v,q,e,g⟩ := insert (norm _ List.mem_cons_self) p gate i
    exact ⟨v,q.trans y,e.trans z,g.trans (by rw [charge,charge];exact Nat.add_le_add_right x _)⟩

end Record
end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc


open Spin.Fold NR15.Tier.Track Finset
namespace Record
variable {a v : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
    {test : Set (Fin n) → (Fin n → ℤ) → ((Fin n → F) →ₗ[F] (Fin n → F)) → Prop}


open Cedar


theorem pin (h : Has (orderTag n κ) k a) : Old.pin n κ k = a.center := by
  have t : (κ.2.1.2 k).1 = a.center.val := h.pin
  simp [Old.pin,t]

theorem norm (h : Read (orderTag n κ) 0 xs) (st : Match.Straight n χ κ) :
    ∀ a ∈ xs, a.values a.center = 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at h
    intro v m
    rcases List.mem_cons.mp m with rfl|q
    · have t := st.diag _ h.1.valid
      rw [Old.delta,pin h.1,h.1.row,Wedge.offset,sub_eq_zero] at t
      simpa [axis] using t
    exact ih h.2 _ q

theorem read_quote (h : Read (orderTag n κ) 0 xs) :
    quote π xs = (replica n π κ).price n xs.length := by
  induction xs with
  | nil =>
    ext i
    simp [quote,Matching.tally]
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at h
    have t : (κ.2.1.2 xs.length).1 = a.center.val := h.1.pin
    have y : Old.area n κ xs.length = a.domain := Set.ext h.1.area
    have z : (κ.2.1.2 xs.length).2.2.2.1 = a.width := h.1.time
    ext i
    rw [quote]
    dsimp only
    rw [ih h.2,Matching.tally,Matching.tally,List.length_cons,sum_range_succ,← add_assoc]
    simp only [Matching.inc,shift,t,y,z,Fin.val_inj]

theorem read_op (h : Read (orderTag n κ) 0 xs) :
    op xs = Old.basis n κ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at h
    have t : Old.advance n κ xs.length = rebase a.center a.values := by
      rw [Old.advance,Old.delta,Old.shear_eq,pin h.1,h.1.row]
    rw [List.length_cons,op,ih h.2,← t]
    rfl

theorem read_charge (h : Read (orderTag n κ) 0 xs) :
    charge gate i xs =
      ∑ k ∈ range xs.length, if i ∈ Old.area n κ k ∧ ¬ gate (Old.area n κ k) then
        (κ.2.1.2 k).2.2.2.1.toNat else 0 := by
  induction xs with
  | nil => simp [charge]
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at h
    have y : Old.area n κ xs.length = a.domain := Set.ext h.1.area
    have z : (κ.2.1.2 xs.length).2.2.2.1 = a.width := h.1.time
    rw [charge,ih h.2,List.length_cons,sum_range_succ,y,z]

theorem read_present (h : Read (orderTag n κ) 0 xs) :
    present test π xs ↔ ∀ k < xs.length, test (Old.area n κ k)
      ((replica n π κ).price n (k+1)) (Old.basis n κ (k+1)) := by
  induction xs with
  | nil => simp [present]
  | cons a xs ih =>
    have m := h
    rw [Read,Nat.zero_add] at m
    have y : Old.area n κ xs.length = a.domain := Set.ext m.1.area
    rw [present,read_quote h,read_op h,List.length_cons,← y,ih m.2]
    constructor
    · rintro ⟨a,b⟩ i g
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ g) with t|rfl
      · exact b i t
      exact a
    exact fun l => ⟨l _ (Nat.lt_succ_self _),fun _ h => l _ (Nat.lt_succ_of_lt h)⟩

end Record
end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}


namespace Arc


open Spin.Fold NR15.Tier.Track Finset
namespace Record
variable {a v : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
    {test : Set (Fin n) → (Fin n → ℤ) → ((Fin n → F) →ₗ[F] (Fin n → F)) → Prop}


open Cedar


open Branched.Reduce Branched.Reduce.Peel

def verify (π : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F)
    (rel : Fin n → Fin n → Prop) (Δ : Set (Fin n)) (gate : Set (Fin n) → Prop)
    (L : Set (Fin n)) (q : Fin n → ℤ) (D : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  gate L → ∃ τ p A,
    (∀ i ∈ L, τ i = π i) ∧
    (∀ i ∈ L, p i = q i) ∧
    (∀ i ∈ L, mat A (axis F i) = D (axis F i)) ∧
    (∀ i ∈ L, ∀ j ∈ L, physical (Spin.form A) i j = J i j) ∧
    Wedge.Spin A ∧ Confined A L ∧ Audible rel Δ L τ p A

theorem meaning (h : Reduce.Stack n κ xs) :
    present (verify π J rel Δ gate) π xs ↔ Gated κ π J rel Δ gate := by
  rw [read_present h.2,← h.1]
  constructor
  · intro t k b m
    obtain ⟨τ,p,A,a,c,d,e,f,g,l⟩ := t k b m
    exact ⟨_,τ,p,A,⟨rfl,a,c,d,e,f,g⟩,l⟩
  intro t k b m
  obtain ⟨L,τ,p,A,d,g⟩ := t k b m
  obtain rfl := d.set
  exact ⟨τ,p,A,d.base,d.tips,d.cols,d.form,d.spin,d.confined,g⟩

theorem folded (h : Reduce.Stack n κ xs) (st : Match.Straight n χ κ)
    (h' : Reduce.Stack n η (Fold.fold xs))
    (g : Gated κ π J rel Δ gate) :
    Gated η π J rel Δ gate ∧ ∀ i, due n η gate i ≤ due n κ gate i := by
  have u (i : Fin n) := compressed (norm h.2 st) ((meaning h).mpr g) gate i
  refine ⟨(meaning h').mp (u 0).1,?_⟩
  intro i
  unfold due
  rw [h.1,h'.1,← read_charge h.2,← read_charge h'.2]
  exact (u i).2.2.2

end Record
end Arc
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

end
