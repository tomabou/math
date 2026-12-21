import WLMI.Delay.SpineCycle

/-! # Repeating the coupled phases to obtain a whole digit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable {N b : ℕ} {y : LocalDesk K n} {u : Wt (n+n)} {s : Finset (Fin (n+n))}
  (G : Three.Gear n N h k) (H : Fast.TreeCost K (Fin n) n a b)
  (J : Kit K n h) (M : Motor K n r h l)

def cost (k : ℕ) (z : ℕ × ℕ) :=
  (z.1+1)*(doneTestTime n+15+cycleTime n r h l k)+z.2*perPivot M

def rounds (f : ℕ) : Jet K (Data K n r) (Data K n r) :=
  Jet.iterate doneTestCode (turn G J M) f

theorem repeat_ok (hy : Holds P y) (ho : Ordered (front (view A)) (partition K n) u y.cfg)
    (hw : Grid u) (hc : Common (front (view A)) (partition K n) s) (hf : s.card = n)
    (hr : defect y.cfg.tab ≤ r) {f : ℕ} (hd : defect y.cfg.tab < f) :
    ∃ z : LocalDesk K n, loop (Layer.step H u) f y.cfg = Option.some z.cfg ∧
    (rounds G J M f).Gives l (store u P y) (f*cycleRisk n N)
      (cost M k (counts H u f y.cfg)+fund M y.1.A) (fun x => x = store u P z) := by
  induction f generalizing y with
  | zero => omega
  | succ f ih =>
    rw [loop,Layer.step,counts]
    by_cases he : defect y.cfg.tab = 0
    · simp only [he,ite_true]
      refine ⟨y,rfl,Jet.stop _ _ ((doneTest_iff ho P).mpr he) rfl ?_⟩
      dsimp only [cost]; omega
    simp only [ite_eq_right he]
    have hh := Nat.pos_of_ne_zero he
    obtain ⟨v,hv,eq,hs⟩ := turn_ok G H J M hy ho hw hc hf hh hr
    obtain ⟨_,hx⟩ := Layer.cycle_ok H ho hw hc hf hh
    have hv' := hx.done
    have hb := hx.progress
    rw [eq] at hv' hb ⊢
    obtain ⟨z,hz,hg⟩ := ih hv hv' (by omega) (by omega)
    refine ⟨z,hz,?_⟩
    rw [Nat.succ_mul,add_comm (f*_)]
    apply Jet.more doneTestCode _ (mt (doneTest_iff ho P).mp he) hs hg
    dsimp only [cost]
    ring_nf; omega

def exitCode : Build K (fun x : Data K n r => header x) 160 := by
  apply Build.limit; unfold header; dsimp only; scalar; decide

def begin (hn : 0 < n) :
    Build K (fun z : Wt (n+n) × Panel K n r × Config K n (n+n) =>
      store z.1 z.2.1 (Rapid.blank z.2.2)) (500+4000000000*(n+n)*n) := by
  apply Build.limit
  · unfold store card Rapid.blank Rapid.shell Thin.A Config.X Config.Y Config.tab Config.A Config.B Config.C
    dsimp only
    apply Build.pair
    · scalar
    · apply Build.pair
      · scalar
      · apply Build.pair
        · apply Build.pair
          · exact (atom .snd).proj₂.proj₁.proj₁.proj₁.proj₁.seq
              (Rapid.oneStart hn (Nat.le_add_right _ _))
          · scalar
        · scalar
  · omega

def digit : Jet K (Wt (n+n) × Panel K n r × Config K n (n+n)) (Portal.Header n) :=
  ((rounds G J M (n+1)).input (begin J.pos)).applyB exitCode

def minutes (k : ℕ) :=
  1000+4000000000*(n+n)*n+
  cost M k (2*MM.root (11*r),11*r*(Nat.clog 2 r+2))
def danger (n N : ℕ) := (n+1)*cycleRisk n N

theorem digit_ok {y : Config K n (n+n)}
    (hb : Budget (front (view A)) (partition K n) u q y s (11*r))
    (hc : Spans P (front (view A))) (hp : y.tab.2.1 = partition K n)
    (hr : defect y.tab ≤ r) :
    (digit G J M).Gives l (u,P,y) (danger n N) (minutes M k)
      (fun x => x = Portal.head (Layer.finish H u y)) := by
  obtain ⟨hh,he⟩ := Rapid.blank_ok y
  have ho : Ordered (front (view A)) (partition K n) u (Rapid.blank y).cfg :=
    he.symm ▸ hb.initial
  have hy : Holds P (Rapid.blank y) := by
    have hg := hc.transport hb.initial.closed.valid.left
    refine ⟨hh,by rw [he];exact hp,hg,?_⟩
    change Spans P (Rapid.blank y).cfg.tab.1.1
    rw [he]; exact hg
  have hd : defect (Rapid.blank y).cfg.tab ≤ r := by rw [he]; exact hr
  obtain ⟨v,hx,hg⟩ := repeat_ok G H J M hy ho hb.integral hb.common hb.full hd
    (f:=n+1) (by unfold defect; omega)
  rw [he] at hx hg
  obtain ⟨_,_,_,_,hs,hm⟩ := Layer.digit H hb
  have ha := Nat.clog_mono_right 2 hr
  have hc' : pivotCount H u y ≤ 11*r*(Nat.clog 2 r+2) :=
    hm.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ha _))
  have hl : cost M k (counts H u (n+1) y) ≤
      cost M k (2*MM.root (11*r),11*r*(Nat.clog 2 r+2)) := by
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hs _))
      (Nat.mul_le_mul_right _ hc')
  have hz : fund M (Rapid.blank y).1.A = 0 := by
    simp only [fund,credit,Rapid.blank,Rapid.shell,Thin.A,Delay.start,zero_mul,add_zero]
  have hh' := Jet.Gives.input (x:=(u,P,y)) (begin J.pos) hg
  apply (Jet.Gives.applyB (Q:=fun x => x = Portal.head (Layer.finish H u y)) exitCode hh' ?_).loosen
  · unfold minutes; rw [hz]; omega
  · exact le_rfl
  · rintro _ rfl
    unfold Layer.finish; rw [hx]; rfl

@[simp] theorem tape :
    (digit G J M).cost = 1+(n+1)*((bits N l).cost+(bits N l).cost+1+
      (bits (n+n) l).cost+1+3) := by
  simp only [digit,Jet.cost_applyB,Jet.cost_input,rounds,Jet.cost_iterate]; rfl

end WLMI.Spine
end

/-! # Time of a digit when the pair count is close to the rank bound -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable {u b : ℕ}

def logs (h l k : ℕ) := (h+1)*Half.logs h l k

theorem logs_hi : (h+1)^2*(l+1) ≤ logs h l k := by
  unfold logs Half.logs; ring_nf; omega

theorem Near.large (ha : Near n r) : n ≤ r * MM.root r := by
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  apply ha.trans
  rw [show r^10 = r^9*r from pow_succ _ 9]
  exact Nat.mul_le_mul_left _ ((root_sq r).trans (Nat.pow_le_pow_right
    (Nat.succ_pos _) (by decide)))

variable (hn : 0 < n) (hr : 0 < r) (ha : Near n r)

include hn hr ha
theorem cycle_le (h l k : ℕ) :
    doneTestTime n + 15 + cycleTime n r h l k ≤ 200000000000*(n*r*logs h l k) := by
  have hw := ha.product hn
  have hu : outer n + 1 ≤ 2048*r :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw
  have hh : (h+1)*(l+1) ≤ logs h l k := by unfold logs Half.logs; ring_nf; omega
  have hl : 0 < logs h l k := by
    unfold logs Half.logs; positivity
  have hm : Half.logs h l k ≤ logs h l k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ht : queryTime n r h l ≤ 41000000*r*logs h l k := by
    unfold queryTime
    rw [mul_assoc (20000*_)]
    exact Nat.mul_le_mul (by omega) logs_hi
  have hj : (r+outer n+1)*(h+1)*(l+1) ≤ 2049*r*logs h l k := by
    rw [mul_assoc]; exact Nat.mul_le_mul (by omega) hh
  have hs : setupFee n r h l ≤ 410000000*(n*r*logs h l k) := by
    unfold setupFee
    rw [mul_assoc (100000*(n+1)),mul_assoc (100000*(n+1))]
    exact (Nat.mul_le_mul (show 100000*(n+1) ≤ 200000*n by omega) hj).trans
      (by ring_nf; omega)
  have hg : readyTime n r ≤ 100000000*n*r := by
    have h₁ : placeTime n r ≤ 40000*n*r := by
      unfold placeTime
      exact (Nat.mul_le_mul (show 10000*(n+1) ≤ 20000*n by omega)
        (show r+1 ≤ 2*r by omega)).trans_eq (by ring)
    have h₂ : partTime n r (outer n) (inner n) ≤ 82000000*n*r := by
      unfold partTime
      exact (Nat.mul_le_mul (show 20000*(n+1) ≤ 40000*n by omega)
        (show r+1+(outer n+1)*(inner n+1) ≤ 2050*r by omega)).trans_eq (by ring)
    have := Nat.mul_pos hn hr
    unfold readyTime; ring_nf at *; omega
  have hp : Portal.time n (width n r) h l k ≤ 30000000000*(n*r*logs h l k) := by
    apply Portal.time_le.trans
    have hd : width n r+1 ≤ 2051*r := by unfold width span; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul (show 6000000*(n+1) ≤ 12000000*n by omega) hd) hm).trans
      (by ring_nf; omega)
  have hi : steps n*workRate n r h l ≤ 2000000000*(n*r*logs h l k) := by
    have he : steps n ≤ 7*n := by unfold steps Layer.limit; omega
    have hy := Nat.mul_pos hr hl
    exact (Nat.mul_le_mul he (show workRate n r h l ≤ 124000000*(r*logs h l k)
      by unfold workRate; ring_nf at ht ⊢; omega)).trans (by ring_nf; omega)
  have h₁ : n*r ≤ n*r*logs h l k := Nat.le_mul_of_pos_right _ hl
  have h₂ := Nat.le_mul_of_pos_right n hr
  have h₃ := Nat.le_mul_of_pos_left r hn
  have h₄ : h+1 ≤ logs h l k := by unfold logs Half.logs; ring_nf; omega
  have h₅ := Nat.mul_le_mul h₂ h₄
  unfold cycleTime beforeTime afterTime phaseFee doneTestTime branchFee headerFee
  have h₇ := Nat.le_mul_of_pos_left (logs h l k) (Nat.mul_pos hn hr)
  unfold readyTime at hg ⊢
  rw [mul_add]
  have h₆ : steps n ≤ 7*n := by unfold steps Layer.limit; omega
  ring_nf at h₁ h₂ h₃ h₅ hs hg hp hi ⊢; omega

theorem root11 : 2*MM.root (11*r)+1 ≤ 15*MM.root r := by
  have hh : MM.root (11*r) ≤ 7*MM.root r := by
    apply sq_le_of_le_sq
    rw [mul_pow]
    have := root_bound (show 0 < 11*r by omega)
    have := root_sq r
    omega
  have he : 0 < MM.root r := Nat.succ_pos _
  omega

def volume (n r h l k : ℕ) := n*r*MM.root r*logs h l k*(Nat.clog 2 r+2)
def digitFactor (W : Supply) := 4000000000000+11*coefficient W

theorem volume_lower (h l k : ℕ) : n*n ≤ volume n r h l k := by
  unfold volume
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by unfold logs Half.logs; positivity))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ha.large

theorem digit_le (W : Supply) (hs : r ≤ n) (h l k : ℕ) :
    minutes (motor (K:=K) W hn hs ha h l) k ≤ digitFactor W*volume n r h l k := by
  have hl := cycle_le hn hr ha h l k
  have hm := Nat.mul_le_mul (root11 hn hr ha) hl
  have hp := pivot_le (K:=K) W hn hs ha h l
  have hh : (h+1)*(l+1) ≤ logs h l k := by unfold logs Half.logs; ring_nf; omega
  have he := Nat.mul_le_mul_left (11*r*(Nat.clog 2 r+2))
    (hp.trans (show _ ≤ coefficient W*n*MM.root r*logs h l k from by
      rw [mul_assoc (coefficient W*n*MM.root r)]; exact Nat.mul_le_mul_left _ hh))
  have hb : n*r*MM.root r*logs h l k ≤ volume n r h l k :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hd := volume_lower hn hr ha h l k
  have hu := Nat.mul_pos hn hn
  have hcost : cost (motor (K:=K) W hn hs ha h l) k
      (2*MM.root (11*r),11*r*(Nat.clog 2 r+2)) ≤
      3000000000000*volume n r h l k+11*coefficient W*volume n r h l k := by
    apply Nat.add_le_add
    · exact hm.trans (by ring_nf at hb ⊢; omega)
    · exact he.trans_eq (by unfold volume; ring)
  unfold minutes digitFactor
  ring_nf at hd hu hcost ⊢; omega

end WLMI.Spine
end
