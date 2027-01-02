import NR53.WindowPlaceCost
import NR53.LadderEnds

/-! Compress distinct keys below a quadratic bound by two stable bounded-key sorts. Each key is an ordinary polynomially bounded index. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset Windows Nested
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {f : Mem ℕ}

def smallKey (n m : ℕ) (f : Mem ℕ) := tab 0 n fun i => f i % m
def highKey (n m : ℕ) (f : Mem ℕ) (a : Windows.Order) :=
  tab 0 n fun i => f (a.2 i) / m
def ordinal (n m : ℕ) (f : Mem ℕ) :=
  let a := Windows.stable n m (smallKey n m f)
  Windows.comp n a (Windows.stable n m (highKey n m f a))

theorem small_limit (n : ℕ) (e : 0 < m) (f : Mem ℕ) :
    ∀ i < n, smallKey n m f i ≤ m := by
  intro i a
  rw [smallKey,tab_in _ _ a]
  exact (Nat.mod_lt _ e).le

theorem high_limit (e : 0 < m) (b : ∀ i < n, f i < m*m) {a : Windows.Order}
    (v : Windows.Valid n a) : ∀ i < n, highKey n m f a i ≤ m := by
  intro i d
  rw [highKey,tab_in _ _ d]
  exact ((Nat.div_lt_iff_lt_mul e).mpr (b _ (v.axis _ d))).le

theorem ordinal_valid (e : 0 < m) (b : ∀ i < n, f i < m*m) :
    Windows.Valid n (ordinal n m f) := by
  have v := Windows.Valid.stable (small_limit n e f)
  exact v.comp (.stable (high_limit e b v))

theorem ordinal_lt (e : 0 < m) (b : ∀ i < n, f i < m*m)
    (u : i < n) (v : j < n) (r : f i < f j) :
    (ordinal n m f).1 i < (ordinal n m f).1 j := by
  let a := Windows.stable n m (smallKey n m f)
  have q : Windows.Valid n a := .stable (small_limit n e f)
  have h := high_limit e b q
  have p : highKey n m f a (a.1 i) = f i / m := by
    rw [highKey,tab_in _ _ (q.place _ u),q.back _ u]
  have z : highKey n m f a (a.1 j) = f j / m := by
    rw [highKey,tab_in _ _ (q.place _ v),q.back _ v]
  unfold ordinal Windows.comp
  dsimp only
  rw [tab_in _ _ u,tab_in _ _ v]
  rcases (show f i / m ≤ f j / m from Nat.div_le_div_right r.le).eq_or_lt with l|l
  · have t : f i % m < f j % m := by
      have a₁ := Nat.mod_add_div (f i) m
      have a₂ := Nat.mod_add_div (f j) m
      rw [l] at a₁
      omega
    exact Seats.stable h (q.place _ v) (Seats.key_lt (small_limit n e f) u v
      (by rw [smallKey,tab_in _ _ u,tab_in _ _ v]; exact t)) (p.trans (l.trans z.symm))
  exact Seats.key_lt h (q.place _ u) (q.place _ v) (by rwa [p,z])

theorem ordinal_eq (e : 0 < m) (ρ : Fin n → ℕ) (h : Function.Injective ρ)
    (q : ∀ i : Fin n, f i.val = ρ i) (r : ∀ i, ρ i < m*m) (i : Fin n) :
    (ordinal n m f).1 i.val = Front.Look.compact ρ i := by
  have b : ∀ j < n, f j < m*m := fun j l => (q ⟨j,l⟩).trans_lt (r _)
  let a := ordinal n m f
  have v : Windows.Valid n a := ordinal_valid e b
  have g (j k : Fin n) (l : ρ j < ρ k) : a.1 j.val < a.1 k.val :=
    ordinal_lt e b j.isLt k.isLt (by rwa [q,q])
  have t : (univ.filter fun j => ρ j < ρ i).image (fun j => a.1 j.val) = range (a.1 i.val) := by
    ext j
    constructor
    · rintro u
      obtain ⟨k,s,rfl⟩ := mem_image.mp u
      exact mem_range.mpr (g _ _ (mem_filter.mp s).2)
    intro l
    have m := mem_range.mp l
    have p := m.trans (v.place _ i.isLt)
    let k : Fin n := ⟨_,v.axis _ p⟩
    have d : a.1 k.val = j := v.forth _ p
    refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,d⟩
    rcases lt_trichotomy (ρ k) (ρ i) with u|u|u
    · exact u
    · rw [h u] at d;omega
    have := g _ _ u
    omega
  have y := congrArg Finset.card t
  rw [card_image_of_injective _ (fun j k u => Fin.ext (v.inj j.isLt k.isLt u)),card_range] at y
  exact y.symm

/-! Cost of deriving both directions of the new permutation by explicit remainder, quotient, and stable-position passes. -/
section
variable {x : I → X} {N M : I → ℕ} {A : I → Mem ℕ}

theorem paid_smallKey (n : Paid F x N T) (m : Paid F x M T) (f : Paid F x A T)
    (t₀ : Budget T) (d : ∀ i, (N i:ℝ) ≤ T i) :
    Paid F x (fun i => smallKey (N i) (M i) (A i)) T := by
  apply (n.pair (m.pair f)).seq
  exact Fixed.left.payTab (.num 0)
    ((Fixed.left.snd.snd.get Fixed.right).rem Fixed.left.snd.fst) _ t₀ d

theorem paid_highKey {L : I → Windows.Order}
    (n : Paid F x N T) (m : Paid F x M T) (f : Paid F x A T) (a : Paid F x L T)
    (t₀ : Budget T) (d : ∀ i, (N i:ℝ) ≤ T i) :
    Paid F x (fun i => highKey (N i) (M i) (A i) (L i)) T := by
  apply (n.pair (m.pair (f.pair a))).seq
  have r := Fixed.left (F:=F) (X:=ℕ × ℕ × Mem ℕ × Windows.Order) (Y:=ℕ)
  exact Fixed.left.payTab (.num 0)
    ((r.snd.snd.fst.get (r.snd.snd.snd.snd.get Fixed.right)).quot r.snd.fst) _ t₀ d

theorem paid_ordinal (n : Paid F x N T) (m : Paid F x M T) (f : Paid F x A T)
    (t₀ : Budget T) (d : ∀ i, (N i:ℝ) ≤ T i) (y : ∀ i, ((M i+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => ordinal (N i) (M i) (A i)) T := by
  have a := ((n.pair m).pair (paid_smallKey n m f t₀ d)).seq (stable_paid _ t₀ d y)
  have b := ((n.pair m).pair (paid_highKey n m f a t₀ d)).seq (stable_paid _ t₀ d y)
  exact (n.pair (a.pair b)).seq (comp_paid _ t₀ d)

end

end NR53.Reserve
