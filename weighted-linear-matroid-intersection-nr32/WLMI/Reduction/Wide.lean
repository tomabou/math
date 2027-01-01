import WLMI.Reduction.Sort
import WLMI.Reduction.Layout
import WLMI.Random.Runtime

/-! # A deterministic, costed verifier for a restriction to any list of columns -/
noncomputable section
namespace WLMI.Reduce
open Model Model.Build Cert MM
variable {K : Type} [Field K] [DecidableEq K] {n r s : ℕ}

abbrev Widen (K : Type) (n r s : ℕ) := Request K n r s × ProofData K r (Size r s)
def expandCode (F : Square) (hr : 0 < r) (hn : r ≤ n) :
    Build K (fun z : Widen K n r s => expand z.1.1 z.1.2 z.2)
      (600+r*(400+120*r)+4*wideFactor F*n*r*root r) := by
  apply limit
  · unfold expand extend
    apply pair
    · apply pair
      · apply pair
        · apply pair
          · apply Build.seq (q := dictionary (leftCode s) F hr hn)
              (f := fun z : Widen K n r s => (z.1.1,z.1.2.1,z.2.1.1.1.1)); scalar
          · apply Build.seq (q := dictionary (rightCode s) F hr hn)
              (f := fun z : Widen K n r s => (z.1.1,z.1.2.2.1,z.2.1.1.1.2)); scalar
        · scalar
      · apply pair
        · apply pair
          · apply pair
            · apply Build.seq (q := dictionary (leftCode s) F hr hn)
                (f := fun z : Widen K n r s => (z.1.1,z.1.2.1,z.2.1.2.1.1.1)); scalar
            · apply Build.seq (q := dictionary (rightCode s) F hr hn)
                (f := fun z : Widen K n r s => (z.1.1,z.1.2.2.1,z.2.1.2.1.1.2)); scalar
          · scalar
        · scalar
    · scalar
  · ring_nf; omega

def priceFactor (F : Square) := 10000+4*wideFactor F

def certifyCode (F : Square) (hr : 0 < r) (hn : r ≤ n) (hs : r ≤ s) :
    Build K (fun z : Request K n r s => certify z.1 z.2)
      (210000*s*r^3 + priceFactor F*n*r*root r) := by
  apply limit
  · apply Build.seq (q := verdictCode)
      (f := fun z : Request K n r s =>
        (z.2.2.2,expand z.1 z.2 (generate (restrict z.1 z.2))))
    apply pair
    · scalar
    · exact ((atom .copy).pair (restrictCode.seq generateCode)).seq (expandCode F hr hn)
  · have ha : 1 ≤ n*r := Nat.mul_pos (hr.trans_le hn) hr
    have hb := Nat.le_mul_of_pos_right n hr
    have hc := Nat.mul_le_mul_right r hn
    have hd := Nat.le_mul_of_pos_right (n*r) (by exact Nat.succ_pos _ : 0 < root r)
    have he : Size r s+1 ≤ 4*s := by unfold Size; omega
    have hf : r+1 ≤ 2*r := by omega
    have hg : (Size r s+1)*(r+1)^3 ≤ 4*s*(2*r)^3 := by gcongr
    have hh : (Size r s+1)*(r+1) ≤ (Size r s+1)*(r+1)^3 :=
      Nat.mul_le_mul_left _ (le_self_pow₀ (by omega) (by decide))
    unfold priceFactor
    ring_nf at ha hb hc hd hg hh ⊢
    omega

end WLMI.Reduce
end

/-!
# One complete attempt

The parameters are sizes of blocks, groups, repetitions and recursion depth.
They are chosen from the dimensions alone.
-/
noncomputable section
namespace WLMI.Reduce
open Model Model.Build MM LV
variable {K : Type} [Field K] [DecidableEq K] {n r b h g l m t : ℕ}

def sortCost (b h m t : ℕ) := 1+b*(15+t+h*(4+m*50))

def restrictionTime (F : Square) (r b h g l t : ℕ) :=
  40+sortCost b h (g*r) t+pruneTime F r b h g l

def attemptTime (F : Square) (r n b h g l t : ℕ) :=
  restrictionTime F r b h g l t +
    (210000*retained b l r (g*r)*r^3 + priceFactor F*n*r*root r)

def maskSource (l m : ℕ) : Source (Tape l m) := .array l (.array m .fair)

def trialTime (F : Square) (r n b h g l t : ℕ) :=
  (maskSource l (g*r)).cost + 1 + attemptTime F r n b h g l t

abbrev TrIn (K : Type) (r n l m : ℕ) := Input K r n × Tape l m

def restrictRandom (hh : 0 < h) (b : ℕ) (A : Sort.Routine K n (h*m) t)
    (d : Fin n) (z : TrIn K r n l m) :=
  prune hh z.1 (layout A d b z.1.2.2) z.2

def restrictRandomCode (F : Square) (hr : 0 < r) (hg : 0 < g) (hh : 0 < h) (b : ℕ)
    (A : Sort.Routine K n (h*(g*r)) t) (d : Fin n) :
    Build K (fun z : TrIn K r n l (g*r) => (restrictRandom hh b A d z,z.1))
      (restrictionTime F r b h g l t) := by
  apply limit
  · apply pair
    · apply Build.seq (q := pruneCode F hr hg hh)
        (f := fun z : TrIn K r n l (g*r) => (z.1,layout A d b z.1.2.2,z.2))
      apply pair
      · scalar
      · apply pair
        · apply Build.seq (q := layoutCode A d b)
            (f := fun z : TrIn K r n l (g*r) => z.1.2.2); scalar
        · scalar
    · scalar
  · unfold restrictionTime sortCost; omega

def attemptCode (F : Square) (hr : 0 < r) (hn : r ≤ n) (hg : 0 < g) (hh : 0 < h)
    (hs : r ≤ retained b l r (g*r))
    (A : Sort.Routine K n (h*(g*r)) t) (d : Fin n) :
    Build K (fun z : TrIn K r n l (g*r) => certify (restrictRandom hh b A d z) z.1)
      (attemptTime F r n b h g l t) :=
  (restrictRandomCode F hr hg hh b A d).seq (certifyCode F hr hn hs)

def attempt (F : Square) (hr : 0 < r) (hn : r ≤ n) (hg : 0 < g) (hh : 0 < h)
    (hs : r ≤ retained b l r (g*r))
    (A : Sort.Routine K n (h*(g*r)) t) (d : Fin n) :
    Instance K r n (Tape l (g*r)) :=
  ⟨maskSource l (g*r),(attemptCode F hr hn hg hh hs A d).program⟩

theorem attempt_ok (F : Square) (hr : 0 < r) (hn : r ≤ n) (hg : 0 < g) (hh : 0 < h)
    (hs : r ≤ retained b l r (g*r)) (A : Sort.Routine K n (h*(g*r)) t) (d : Fin n)
    (hd : n ≤ b*(h*(g*r))) (hl : 2*(r*r) ≤ 2^l) (x : Input K r n) :
    let p := attempt F hr hn hg hh hs A d
    Safe p x (Correct x) ∧ Fast p x (trialTime F r n b h g l t) ∧ Success p x 2 := by
  let p := attempt F hr hn hg hh hs A d
  let c := attemptCode F hr hn hg hh hs A d
  have hv (w : Tape l (g*r)) : (p.run x w).1 = certify (restrictRandom hh b A d (x,w)) x :=
    (c.spec (x,w)).1
  refine ⟨?_,?_,?_⟩
  · intro w y hy
    exact certify_safe ((hv w).symm.trans hy)
  · intro w
    exact Nat.add_le_add_left (c.spec (x,w)).2 _
  · change Success p x 2
    unfold Success
    have he := mass_congr (P := fun w => (p.run x w).1 = none)
      (Q := fun w => certify (restrictRandom hh b A d (x,w)) x = none)
      (fun w => by rw [hv w])
    rw [he]
    have hh' : 2*mass (fun w : Tape l (g*r) => certify (restrictRandom hh b A d (x,w)) x = none)
        ≤ Fintype.card (Tape l (g*r)) :=
      success_half (x := x) (E := layout A d b x.2.2) (l := l) hh (ranked_layout A d hd x.2.2) hl
    omega

end WLMI.Reduce
end

/-! # Explicit sizing of blocks, passes and the cost of one attempt -/
noncomputable section
namespace WLMI.Reduce
open Model MM LV
variable {n r : ℕ}

def tiles (r : ℕ) := r*root r
def groupCount (r : ℕ) := r^3*root r
def width (r : ℕ) := groupCount r*(tiles r*r)
def copies (r : ℕ) := 2*logR r
def blocks (n r : ℕ) := n / width r + 1
def sortDepth (r : ℕ) := 6*logR r
def sortTime (r : ℕ) := 500*(sortDepth r+1)*width r

theorem tile_pos (hr : 0 < r) : 0 < tiles r := Nat.mul_pos hr (Nat.succ_pos _)
theorem group_pos (hr : 0 < r) : 0 < groupCount r := Nat.mul_pos (Nat.pow_pos hr) (Nat.succ_pos _)
theorem width_pos (hr : 0 < r) : 0 < width r :=
  Nat.mul_pos (group_pos hr) (Nat.mul_pos (tile_pos hr) hr)

theorem root_cost (hr : 0 < r) : root r ^ 2 ≤ 4*r := by
  have h : 1 ≤ Nat.sqrt r := (Nat.le_sqrt).mpr (by simpa using (show 1 ≤ r from hr))
  have h' := Nat.sqrt_le r
  unfold root
  nlinarith

theorem width_eq (r : ℕ) : width r = r^5*root r^2 := by
  unfold width tiles groupCount
  ring

theorem width_bound (hr : 0 < r) : width r ≤ 4*r^6 := by
  rw [width_eq]
  calc
    _ ≤ r^5*(4*r) := Nat.mul_le_mul_left _ (root_cost hr)
    _ = _ := by ring

theorem sorting_bound (hr : 0 < r) : width r ≤ 2^sortDepth r := by
  have h : 2*r ≤ 2^logR r := Nat.le_pow_clog (by decide) _
  apply (width_bound hr).trans
  unfold sortDepth
  rw [mul_comm 6 (logR r),pow_mul]
  exact (show 4*r^6 ≤ (2*r)^6 by ring_nf; omega).trans (Nat.pow_le_pow_left h 6)

theorem copies_bound (r : ℕ) : 2*(r*r) ≤ 2^copies r := by
  have h : 2*r ≤ 2^logR r := Nat.le_pow_clog (by decide) _
  unfold copies
  rw [mul_comm 2 (logR r),pow_mul]
  exact (show 2*(r*r) ≤ (2*r)^2 by ring_nf; omega).trans (Nat.pow_le_pow_left h _)

theorem retained_bound (hr : 0 < r) (n : ℕ) :
    r ≤ retained (blocks n r) (copies r) r (tiles r*r) := by
  unfold retained
  have hc : 0 < copies r := Nat.mul_pos (by decide) (log_pos hr)
  exact (((Nat.le_mul_of_pos_right r hr).trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (tile_pos hr) hr))).trans
    (Nat.le_mul_of_pos_left _ hc)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem covered_width (hr : 0 < r) (n : ℕ) : n ≤ blocks n r * width r := by
  have h := Nat.mod_add_div n (width r)
  have h' := Nat.mod_lt n (width_pos hr)
  rw [mul_comm] at h
  unfold blocks
  rw [Nat.succ_mul]
  omega

theorem volume (hr : 0 < r) (hn : r^6 ≤ n) : blocks n r * width r ≤ 5*n := by
  unfold blocks
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self n (width r)
  have := width_bound hr
  omega

def c₀ (F : Square) := 500000 + 2*aggPrice F

/-- The r⁷√r terms account for both the compressed deterministic solver
and all passes of ordinary elimination on the group vectors. -/
theorem arithmetic (F : Square) (n b r : ℕ) (hb : 1 ≤ b) (hr : 0 < r) :
    trialTime F r n b (groupCount r) (tiles r) (copies r) (sortTime r) ≤
      c₀ F * (b * width r) * r * root r * logR r + priceFactor F*n*r*root r := by
  have h₁ := log_pos hr
  have h₂ : 0 < root r := Nat.succ_pos _
  have h₃ := root_sq r
  unfold trialTime maskSource
  simp only [Source.cost,attemptTime,restrictionTime,sortCost,pruneTime,retained,onePass,
    c₀,sortTime,sortDepth,copies,width,tiles,groupCount]
  generalize logR r = L at h₁ ⊢
  generalize root r = z at h₂ h₃ ⊢
  have h₄ := Nat.mul_le_mul_left (430000*b*L*r^6*z) h₃
  have aux (i j : ℕ) (hi : i ≤ 6) (hj : j ≤ 3) :
      b*L*r^i*z^j ≤ b*L*r^6*z^3 := by gcongr
  have h₅ := aux 0 0 (by decide) (by decide)
  have h₆ := aux 2 0 (by decide) (by decide)
  have h₇ := aux 3 1 (by decide) (by decide)
  have h₈ := aux 4 0 (by decide) (by decide)
  have h₉ := aux 4 1 (by decide) (by decide)
  have ha := aux 5 1 (by decide) (by decide)
  have hc := aux 5 2 (by decide) (by decide)
  have he := aux 2 1 (by decide) (by decide)
  have hf := Nat.le_mul_of_pos_left L hb
  have hg := Nat.le_mul_of_pos_right b h₁
  have hh := Nat.mul_le_mul_right (r^3*z) hg
  have hi := Nat.mul_le_mul_right (r^5*z^2) hg
  have hj := Nat.mul_le_mul_right (r^2*z) hf
  ring_nf at h₄ h₅ h₆ h₇ h₈ h₉ ha hc he hf hg hh hi hj ⊢
  omega

def price (F : Square) := 5*c₀ F+priceFactor F

theorem wide_time (F : Square) (hr : 0 < r) (hn : r^6 ≤ n) :
    trialTime F r n (blocks n r) (groupCount r) (tiles r) (copies r) (sortTime r) ≤
      budget (price F) 1 n r := by
  refine (arithmetic F n _ r (Nat.succ_pos _) hr).trans ?_
  have h := volume hr hn
  have hl := log_pos hr
  calc
    _ ≤ c₀ F * (5*n) * r * root r * logR r +
        priceFactor F*n*r*root r * logR r :=
      Nat.add_le_add (by gcongr c₀ F * ?_ * r * root r * logR r; exact h) (Nat.le_mul_of_pos_right _ hl)
    _ = _ := by unfold budget price; ring

end WLMI.Reduce
end

/-!
# Unconditional Las Vegas theorem for n ≥ r⁶

Every output is correct even if all random masks are adversarial.
Uniform expected cost is O(n r^(3/2) log²(2r)) in this range.
-/
noncomputable section
namespace WLMI.Reduce
open Model MM LV
variable {K : Type} [Field K] [DecidableEq K] {n r : ℕ}

abbrev Bits (r : ℕ) := Tape (copies r) (tiles r*r)
abbrev Randomness (r : ℕ) := Fin (rounds 2 r) → Bits r

def blockSorter (K : Type) [Field K] [DecidableEq K] (d : Fin n) (hr : 0 < r) :
    Sort.Routine K n (groupCount r*(tiles r*r)) (sortTime r) :=
  Sort.order d (sortDepth r) (width_pos hr) (sorting_bound hr)

def trial (K : Type) [Field K] [DecidableEq K] (F : Square) (hr : 0 < r) (hn : r ≤ n) :
    Instance K r n (Bits r) :=
  let d : Fin n := ⟨0,hr.trans_le hn⟩
  attempt F hr hn (tile_pos hr) (group_pos hr) (retained_bound hr n)
    (blockSorter K d hr) d

theorem trial_ok (F : Square) (hr : 0 < r) (hn : r ≤ n) (hv : r^6 ≤ n) (x : Input K r n) :
    Safe (trial K F hr hn) x (Correct x) ∧
    Fast (trial K F hr hn) x (budget (price F) 1 n r) ∧
    Success (trial K F hr hn) x 2 := by
  let d : Fin n := ⟨0,hr.trans_le hn⟩
  obtain ⟨hc,ht,hs⟩ := attempt_ok F hr hn (tile_pos hr) (group_pos hr) (retained_bound hr n)
    (blockSorter K d hr) d (covered_width hr n) (copies_bound r) x
  exact ⟨hc,fun w => (ht w).trans (wide_time F hr hv),hs⟩

def program (K : Type) [Field K] [DecidableEq K] (F : Square) (hr : 0 < r) (hn : r ≤ n) :
    Program K (Input K r n) (Output r n) (Randomness r) :=
  cutoff (trial K F hr hn) 2

def C (F : Square) := afterCost 2 (price F)
def D (F : Square) := afterWorst (C F) 2

theorem meets_wide (F : Square) (hr : 0 < r) (hn : r ≤ n) (hv : r^6 ≤ n) (x : Input K r n) :
    Meets (program K F hr hn) x (C F) 2 (D F) := by
  obtain ⟨hc,ht,hs⟩ := trial_ok F hr hn hv x
  exact LV.combine (a := 2) (b := 0) (hr.trans_le hn) hr hc ht (by decide) (by simp) hs

end WLMI.Reduce
end
