import GMP.Near.Jump.Index

/-!
# Bottom-up recurrence of all jump pointers

For an unaligned slot the previous floor and its single next digit
suffice to obtain the next floor. The positive digits are filled in
increasing order from a single-unit jump.
-/

namespace GMP.Near.Jump

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual

def floorNext (t : Array ℕ) (z : Journal) (D U k v : ℕ) :=
  let w := get t D U k 0 v
  get t D U k (depth z w / D^k % D) w

def advance (t : Array ℕ) (z : Journal) (D U k d v : ℕ) :=
  if d = 0 then
    if k = 0 then v else floorNext t z D U (k-1) v
  else if d = 1 then
    if k = 0 then (if parent z v = 0 then v else parent z v) else get t D U (k-1) D v
  else get t D U k 1 (get t D U k (d-1) v)

variable {s : Store} {a : Tape} {z : Journal} {R N K H D U k d u v w i j h r : ℕ} {t : Array ℕ}

theorem floor_formula (pos : 0 < D) (h k : ℕ) :
    atLevel D k (atLevel D k 0 h / D^k % D) (atLevel D k 0 h) = atLevel D (k+1) 0 h := by
  have power := Nat.pow_pos (n := k) pos
  have scale := Nat.div_add_mod (h/D^k) D
  have sub : h/D^k-h/D^k%D = D*(h/D^k/D) := by omega
  have eq : h/(D^(k+1))*D^(k+1) = h/D^k*D^k-(h/D^k%D)*D^k := by
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.sub_mul,sub]
    ac_rfl
  simp only [atLevel,ite_true,Nat.mul_div_cancel _ power,eq]
  split
  next rem => rw [rem,Nat.zero_mul,Nat.sub_zero]
  rfl

theorem one_formula (pos : 0 < D) (h k : ℕ) :
    atLevel D k D h = atLevel D (k+1) 1 h := by
  simp [atLevel,pos.ne',pow_succ']

theorem more_formula (D h k d : ℕ) :
    atLevel D k 1 (atLevel D k (d+1) h) = atLevel D k (d+2) h := by
  simp only [atLevel,Nat.succ_ne_zero,ite_false,Nat.zero_mul,Nat.zero_add,Nat.sub_sub,
    Nat.succ_mul]

theorem parent_at (links : Linked s a R N K H z) (hv : Live a v) (D : ℕ) :
    AtDepth s a z v (atLevel D 0 1 (depth z v)) (if parent z v = 0 then v else parent z v) := by
  simp only [atLevel,one_ne_zero,ite_false,pow_zero,one_mul]
  by_cases zero : parent z v = 0
  · rw [ite_eq_left zero]
    have dep := (links.depth_root hv).mpr ((links.root_iff hv).mp zero)
    exact ⟨hv,Above.refl ..,by omega⟩
  rw [ite_eq_right zero]
  obtain ⟨live,above⟩ := (links.link hv).active zero
  exact ⟨live,above.1,by rw [(links.link hv).depth_parent zero,Nat.add_sub_cancel]⟩

theorem advance_spec (links : Linked s a R N K H z) (base : 2 ≤ D)
    (hd : d ≤ D) (hv : Live a v)
    (old : ∀ {i j w}, j ≤ D → Live a w →
      address D a.size i j w < address D a.size k d v →
      CorrectAt s a z D t i j w) :
    AtDepth s a z v (atLevel D k d (depth z v)) (advance t z D a.size k d v) := by
  have pos : 0 < D := by omega
  cases d with
  | zero =>
    cases k with
    | zero =>
      simpa [advance,atLevel] using AtDepth.self s z hv
    | succ k =>
      have prev : AtDepth s a z v (atLevel D k 0 (depth z v)) (up t D a v k 0) :=
        old (Nat.zero_le _) hv (scale_lt (Nat.lt_succ_self _) (Nat.zero_le _) hv.bound _ _)
      let w := up t D a v k 0
      let j := depth z w / D^k % D
      have le : j ≤ D := (Nat.mod_lt _ pos).le
      have more : AtDepth s a z w (atLevel D k j (depth z w)) (up t D a w k j) :=
        old le prev.live (scale_lt (Nat.lt_succ_self _) le prev.live.bound _ _)
      have ans := prev.trans more
      have level : atLevel D k j (depth z w) = atLevel D (k+1) 0 (depth z v) := by
        unfold j w
        rw [prev.level,floor_formula pos]
      rw [level] at ans
      exact ans
  | succ d =>
    cases d with
    | zero =>
      cases k with
      | zero => exact parent_at links hv D
      | succ k =>
        have previous : AtDepth s a z v (atLevel D k D (depth z v)) (up t D a v k D) :=
          old le_rfl hv (scale_lt (Nat.lt_succ_self _) le_rfl hv.bound _ _)
        rw [one_formula pos] at previous
        exact previous
    | succ d =>
      have prev : AtDepth s a z v (atLevel D k (d+1) (depth z v)) (up t D a v k (d+1)) :=
        old (by omega) hv (digit_lt (Nat.lt_succ_self _) hv.bound _ _ _)
      have more : AtDepth s a z _ (atLevel D k 1 _) (up t D a _ k 1) :=
        old (show 1 ≤ D from pos) prev.live (digit_lt (by omega) prev.live.bound _ _ _)
      have ans := prev.trans more
      rw [prev.level,more_formula] at ans
      exact ans

end GMP.Near.Jump
