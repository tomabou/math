import GMP.Near.Virtual.Setup

/-!
# Constant-scale virtual ancestor tables

At each scale k an aligned jump of d units moves up d·D^k levels.
The entry d=0 stores the ancestor at the preceding multiple of D^k.
This auxiliary entry allows the same indexing at unaligned vertices.
-/

namespace GMP.Near.Jump

open GMP.Cluster GMP.Reduction.ArrayCode GMP.Near.Sample GMP.Near.Virtual

def address (D U k d v : ℕ) := (k*(D+1)+d)*U+v

def cells (D U : ℕ) := 37*(D+1)*U

def atLevel (D p d h : ℕ) := if d = 0 then h/(D^p)*D^p else h-d*(D^p)

def get (t : Array ℕ) (D U k d v : ℕ) := load t (address D U k d v)

def up (t : Array ℕ) (D : ℕ) (a : Tape) (v k d : ℕ) := get t D a.size k d v

structure AtDepth (s : Store) (a : Tape) (z : Journal) (v h u : ℕ) : Prop where
  live : Live a u
  above : Above s a u v
  level : depth z u = h

def CorrectAt (s : Store) (a : Tape) (z : Journal) (D : ℕ) (t : Array ℕ) (k d v : ℕ) :=
  AtDepth s a z v (atLevel D k d (depth z v)) (up t D a v k d)

structure Directory (s : Store) (a : Tape) (z : Journal) (D : ℕ) (t : Array ℕ) : Prop where
  base : 2 ≤ D
  jump : ∀ {k d v}, k ≤ 36 → d ≤ D → Live a v → CorrectAt s a z D t k d v

variable {s : Store} {a : Tape} {z : Journal} {R N K H D U k d u v w i j h r : ℕ} {t : Array ℕ}

theorem AtDepth.self (s : Store) (z : Journal) (live : Live a v) :
    AtDepth s a z v (depth z v) v := ⟨live,Above.refl ..,rfl⟩

theorem AtDepth.trans (p : AtDepth s a z v h u) (q : AtDepth s a z u r w) :
    AtDepth s a z v r w := ⟨q.live,q.above.trans p.above,q.level⟩

theorem AtDepth.unique (p : AtDepth s a z v h u) (q : AtDepth s a z v h w)
    (links : Linked s a R N K H z) (hv : Live a v) : u = w := by
  have own := links.reg.tree.start (links.reg.valid hv).2
  have same := p.above.1.trans q.above.1.symm
  rcases links.reg.tree.comparable (links.reg.valid p.live).2 (links.reg.valid q.live).2
      (p.above.2.owns own) (q.above.2.owns own) with left|right
  · exact links.eq_depth p.live q.live ⟨same,left⟩ (q.level.trans p.level.symm).le
  exact (links.eq_depth q.live p.live ⟨same.symm,right⟩ (p.level.trans q.level.symm).le).symm

theorem Directory.positive (h : Directory s a z D t) : 0 < D := Nat.lt_of_succ_lt h.base

theorem Directory.at (p : Directory s a z D t) (hv : Live a v) (hk : k ≤ 36)
    (hd : d ≤ D) : AtDepth s a z v (atLevel D k d (depth z v)) (up t D a v k d) :=
  p.jump hk hd hv

theorem Directory.lower (p : Directory s a z D t) (hv : Live a v) (hk : k ≤ 36)
    (hd : d ≤ D) (pos : 0 < d) : AtDepth s a z v (depth z v-d*D^k) (up t D a v k d) := by
  have result := p.at hv hk hd
  rw [atLevel,ite_eq_right pos.ne'] at result
  exact result

theorem Directory.aligned (p : Directory s a z D t) (hv : Live a v) (hk : k ≤ 36) :
    AtDepth s a z v (depth z v/(D^k)*D^k) (up t D a v k 0) := p.at hv hk (Nat.zero_le _)

theorem pair_lt {x y z : ℕ} (lt : x < y) (room : v < z) : x*z+v < y*z := by
  have le := Nat.mul_le_mul_right z lt
  rw [Nat.succ_mul] at le
  omega

theorem address_lt (hk : k ≤ 36) (hd : d ≤ D) (hv : v < U) :
    address D U k d v < cells D U :=
  pair_lt (pair_lt (Nat.lt_succ_of_le hk) (Nat.lt_succ_of_le hd)) hv

theorem scale_lt {p : ℕ} (lt : p < k) (hd : d ≤ D) (hv : v < U) (e w : ℕ) :
    address D U p d v < address D U k e w := by
  have l := pair_lt (pair_lt (z := D+1) lt (Nat.lt_succ_of_le hd)) hv
  exact l.trans_le ((Nat.mul_le_mul_right _ (Nat.le_add_right _ e)).trans (Nat.le_add_right _ w))

theorem digit_lt {e : ℕ} (lt : d < e) (hv : v < U) (D k w : ℕ) :
    address D U k d v < address D U k e w :=
  (pair_lt (Nat.add_lt_add_left lt (k*(D+1))) hv).trans_le (Nat.le_add_right _ _)

theorem unpack {x y z i : ℕ} (lt : i < x*y*z) :
    i/z/y < x ∧ i/z%y < y ∧ i%z < z ∧ ((i/z/y)*y+i/z%y)*z+i%z = i := by
  have y0 : 0 < y := by by_contra! no; rw [Nat.eq_zero_of_le_zero no] at lt; simp at lt
  have z0 : 0 < z := by by_contra! no; rw [Nat.eq_zero_of_le_zero no] at lt; simp at lt
  refine ⟨(Nat.div_lt_iff_lt_mul y0).mpr ((Nat.div_lt_iff_lt_mul z0).mpr lt),
    Nat.mod_lt _ y0,Nat.mod_lt _ z0,?_⟩
  rw [Nat.mul_comm _ y,Nat.div_add_mod,Nat.mul_comm _ z,Nat.div_add_mod]

theorem decode (hd : d ≤ D) (hv : v < U) :
    (address D U k d v /U/(D+1)) = k ∧
    (address D U k d v /U%(D+1)) = d ∧ address D U k d v%U = v := by
  have p := (Nat.div_mod_unique (Nat.zero_lt_of_lt hv)).mpr
    (show v+U*(k*(D+1)+d) = address D U k d v ∧ v < U from
      ⟨by rw [address,Nat.add_comm,Nat.mul_comm U],hv⟩)
  have q := (Nat.div_mod_unique (Nat.succ_pos D)).mpr
    (show d+(D+1)*k = k*(D+1)+d ∧ d < D+1 from ⟨by ac_rfl,Nat.lt_succ_of_le hd⟩)
  rw [p.1]
  exact ⟨q.1,q.2,p.2⟩

end GMP.Near.Jump
