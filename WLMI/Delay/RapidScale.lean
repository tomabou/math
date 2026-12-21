import WLMI.Delay.Rapid
import WLMI.Delay.RapidCycle
import WLMI.Random.Shared
import WLMI.Scaling.LayerTheorem

/-! # Materialization at the end of one digit -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}
open MM Delay

def blank (V : Config K r n) :=
  shell (Delay.start (outer_pos _) (inner_pos _) (K := K) V.tab.1.1,
    Delay.start (outer_pos _) (inner_pos _) (K := K) V.tab.2.1) V

omit [DecidableEq K] in
theorem blank_ok (V : Config K r n) :
    Sparse.Honest (blank V).1.1 ∧ (blank V).cfg = V := by
  have ha := start_active (outer_pos r) (inner_pos r) (K := K) V.tab.1.1
  have hb := start_active (outer_pos r) (inner_pos r) (K := K) V.tab.2.1
  have he := ha.left
  have hf := hb.left
  change (Delay.start (outer_pos r) (inner_pos r) (K := K) V.tab.1.1).1.out = _ at he
  change (Delay.start (outer_pos r) (inner_pos r) (K := K) V.tab.2.1).1.out = _ at hf
  constructor
  · constructor
    · dsimp only [blank,shell]; rw [he]; exact ha
    · dsimp only [blank,shell]; rw [hf]; exact hb
  · dsimp only [blank,Desk.cfg,shell,Sparse.Thin.frame,Sparse.Thin.pair,Sparse.Thin.A,
      Sparse.Thin.B,Sparse.Thin.names,Sparse.Thin.X,Sparse.Thin.Y,Sparse.Thin.U,Sparse.Thin.V,
      Sparse.Thin.C]
    rw [he,hf]

omit [DecidableEq K] in
theorem blank_fund (V : Config K r n) (M : MM.Shapes) :
    Sparse.reserve M h l (blank V).1.1 = 0 := by
  simp only [Sparse.reserve,Sparse.fund,credit,blank,shell,Delay.start,zero_mul,add_zero]

def oneStart (hr : 0 < r) (hn : r ≤ n) :
    Build K (fun A : Tab K r n => Delay.start (outer_pos r) (inner_pos r) (K := K) A)
      (4000000000*n*r) :=
  (startCode (outer_pos r) (inner_pos r)).limit (initial_le hr hn)

def loadFee (n r : ℕ) := 300+8000000000*n*r
def load (hr : 0 < r) (hn : r ≤ n) :
    Build K (fun v : Config K r n => blank v) (loadFee n r) := by
  apply Build.limit
  · unfold blank shell
    apply pair
    · apply pair
      · exact pair ((atom .fst).proj₁.proj₁.proj₁.seq (oneStart hr hn))
          ((atom .fst).proj₁.proj₂.proj₁.seq (oneStart hr hn))
      · unfold Config.tab Config.X Config.Y Config.A Config.B Config.C; scalar
    · scalar
  · unfold loadFee; ring_nf; omega

def oneUnload (M : MM.Shapes) (hr : 0 < r) (hn : r ≤ n) :
    Build K (fun z : Dict K r n => (z.1.out : Tab K r n)) (big M r n + 4) := by
  apply Build.limit
  · exact ((atom .fst).seq (flushCode (smallMiddle M hr hn)
      (smallLeft M hr hn) (fullRight M hr hn))).proj₁
  · change 2 + big M r n + 2 ≤ _
    omega

def unloadFee (M : MM.Shapes) (n r : ℕ) := 200+2*big M r n
def unload (M : MM.Shapes) (hr : 0 < r) (hn : r ≤ n) :
    Build K (fun z : Desk K r n => z.cfg) (unloadFee M n r) := by
  apply Build.limit
  · unfold Desk.cfg Sparse.Thin.frame Sparse.Thin.pair
    apply pair
    · apply pair
      · apply pair
        · exact pair ((atom .fst).proj₁.proj₁.seq (oneUnload M hr hn)) (atom .fst).proj₂.proj₁.proj₁.proj₁
        · exact pair ((atom .fst).proj₁.proj₂.seq (oneUnload M hr hn)) (atom .fst).proj₂.proj₁.proj₁.proj₂
      · unfold Sparse.Thin.X Sparse.Thin.Y Sparse.Thin.U Sparse.Thin.V Sparse.Thin.C; scalar
    · scalar
  · unfold unloadFee; omega

end WLMI.Rapid
end

/-! # Actual phase and pivot counts of the delayed search -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}
variable (J : Kit K r n N h k l) {z : Desk K r n}
  {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)
variable (M : MM.Shapes)

def work (n r h l k : ℕ) (z : ℕ × ℕ) :=
  1+(z.1+1)*stepFee n r h l k+z.2*Sparse.moveRate M h l n r

theorem work_add (n r h l k : ℕ) (z : ℕ × ℕ) (t : ℕ) :
    work M n r h l k (z.1+1,t+z.2) =
      stepFee n r h l k+t*Sparse.moveRate M h l n r+work M n r h l k z := by
  unfold work; dsimp only; ring

theorem chain {fuel : ℕ} (hz : Sparse.Honest z.1.1) (ho : Ordered D F w z.cfg)
    (hw : Grid w) (hc : Common D F R) (hr : R.card = r) (hf : defect z.cfg.tab < fuel) :
    ∃ v : Desk K r n, Sparse.Honest v.1.1 ∧
      loop (Layer.step H w) fuel z.cfg = Option.some v.cfg ∧
    Likely (fun b : Bits N l =>
      let out := loopRun (fun u => (step J M).run ((w,b),u)) fuel z
      out.1 = Option.some v ∧ out.2 + Sparse.reserve M h l v.1.1 ≤
        work M n r h l k (counts H w fuel z.cfg) + Sparse.reserve M h l z.1.1)
      (fuel*cycleRisk n r N) := by
  induction fuel generalizing z with
  | zero => omega
  | succ fuel ih =>
    by_cases he : defect z.cfg.tab = 0
    · refine ⟨z,hz,by rw [loop,Layer.step,ite_eq_left he],?_⟩
      apply certain
      intro b
      obtain ⟨ha,hb⟩ := stop (w := w) (z := z) J M b he
      dsimp only
      rw [loopRun,ha,counts,ite_eq_left he]
      refine ⟨rfl,?_⟩
      simp only [addCost,work,zero_add,one_mul,zero_mul,add_zero]
      omega
    obtain ⟨δ,hj⟩ := Layer.cycle_ok H ho hw hc hr (Nat.pos_of_ne_zero he)
    obtain ⟨z',hz',he',ha⟩ := advance J H M hz ho hw hc hr (Nat.pos_of_ne_zero he)
    have ho' := hj.done
    have hp := hj.progress
    rw [he'] at ho' hp
    obtain ⟨v,hv,hl,hb⟩ := ih hz' ho' (by omega)
    refine ⟨v,hv,by rw [loop,Layer.step,ite_eq_right he,he']; exact hl,?_⟩
    rw [Nat.succ_mul fuel (cycleRisk n r N),Nat.add_comm (fuel*cycleRisk n r N)]
    apply (ha.and hb).map
    rintro b ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    dsimp only
    rw [loopRun,h₁,counts,ite_eq_right he,he']
    refine ⟨h₃,?_⟩
    dsimp only [addCost]
    rw [work_add]
    omega

def wrapper {X Y : Type} (f : Cmd K (X × Y) (Y ⊕ Y)) (r : ℕ) :
    Cmd K (X × Y) (Option Y) :=
  .repeatUntil (r+1) (.atom .snd)
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) f)

theorem wrap_ok {X Y : Type} (f : Cmd K (X × Y) (Y ⊕ Y)) (r : ℕ)
    (x : X) (z v : Y) {c d t : ℕ}
    (ha : (loopRun (fun u => f.run (x,u)) (r+1) z).1 = Option.some v)
    (hb : (loopRun (fun u => f.run (x,u)) (r+1) z).2 + c ≤ d+t) :
    ((wrapper f r).run (x,z)).1 = Option.some v ∧
    ((wrapper f r).run (x,z)).2+c ≤ 2+(r+1)*4+d+t := by
  obtain ⟨hu,ht⟩ := Sparse.loop_overhead (fun u => f.run (x,u)) 4 (r+1) z
  simp only [wrapper,Cmd.run,Atom.ticks,addCost]
  refine ⟨hu.trans ha,?_⟩
  dsimp only [addCost] at ht
  have aux (a b : ℕ) (hx : a ≤ b+(r+1)*4) (hy : b+c ≤ d+t) :
      1+1+a+c ≤ 2+(r+1)*4+d+t := by omega
  exact aux _ _ ht hb

def loopCode : Cmd K (Input K r n N l) (Option (Desk K r n)) :=
  wrapper (step J M) r

theorem repeat_ok (hz : Sparse.Honest z.1.1) (ho : Ordered D F w z.cfg)
    (hw : Grid w) (hc : Common D F R) (hr : R.card = r) :
    ∃ v : Desk K r n, Sparse.Honest v.1.1 ∧ Layer.finish H w z.cfg = v.cfg ∧
    Likely (fun b : Bits N l =>
      let out := (loopCode J M).run ((w,b),z)
      out.1 = Option.some v ∧ out.2 + Sparse.reserve M h l v.1.1 ≤
        2+(r+1)*4+work M n r h l k (counts H w (r+1) z.cfg)+Sparse.reserve M h l z.1.1)
      ((r+1)*cycleRisk n r N) := by
  obtain ⟨v,hv,he,hh⟩ := chain J H M (fuel := r+1) hz ho hw hc hr (by unfold defect; omega)
  refine ⟨v,hv,by rw [Layer.finish,he]; rfl,hh.map ?_⟩
  rintro b ⟨ha,hb⟩
  exact wrap_ok (step J M) r (w,b) z v ha hb

end WLMI.Rapid
end

/-! # Delayed refinement on the same tape across all distance phases -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}
variable (J : Kit K r n N h k l) {z : Desk K r n}
  {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)
variable (M : MM.Shapes)

abbrev Raw (K : Type) (r n N l : ℕ) := (Wt n × Bits N l) × Config K r n

def convert {X Y Z : Type} (f : Cmd K X Y) (g : Cmd K (Z × Y) (Option Y))
    (u : Cmd K Y X) : Cmd K (Z × X) X :=
  .option (.seq (.pair (.atom .fst) (.seq (.atom .snd) f)) g) (.atom .snd)
    (.seq (.atom .snd) u)

theorem convert_ok {X Y Z : Type} {f : Cmd K X Y} {g : Cmd K (Z × Y) (Option Y)}
    {u : Cmd K Y X} {x x' : X} {y y' : Y} {z : Z} {a b c : ℕ}
    (hf : (f.run x).1 = y ∧ (f.run x).2 ≤ a) (hg : (g.run (z,y)).1 = Option.some y')
    (ht : (g.run (z,y)).2 ≤ b) (hu : (u.run y').1 = x' ∧ (u.run y').2 ≤ c) :
    ((convert f g u).run (z,x)).1 = x' ∧ ((convert f g u).run (z,x)).2 ≤ a+b+c+6 := by
  simp only [convert,Cmd.run,Atom.ticks,hf.1,hg,hu.1,addCost]
  exact ⟨trivial,by have := hf.2; have := hu.2; omega⟩

def refineCode : Cmd K (Raw K r n N l) (Config K r n) :=
  convert (load J.trees.pos J.trees.size).program (loopCode J M)
    (unload M J.trees.pos J.trees.size).program

def digitRisk (n r N : ℕ) := (r+1)*cycleRisk n r N

def bill (n r h l k U : ℕ) :=
  20+loadFee n r+(r+1)*4+work M n r h l k
    (2*MM.root U,U*(Nat.clog 2 r+2))+unloadFee M n r

theorem work_le {z : Wt n} {v : Config K r n} {U : ℕ}
    (g : Budget D F w z v R U) :
    work M n r h l k (counts H w (r+1) v) ≤
      work M n r h l k (2*MM.root U,U*(Nat.clog 2 r+2)) := by
  obtain ⟨_,_,_,_,ha,hb⟩ := digit H g
  have hh : Nat.clog 2 (defect v.tab) ≤ Nat.clog 2 r :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((Nat.sub_le _ _).trans (Nat.le_pow_clog (by decide) r))
  have hp : pivotCount H w v ≤ U*(Nat.clog 2 r+2) := hb.trans (by gcongr)
  unfold work
  unfold passCount at ha
  unfold pivotCount at hp
  dsimp only
  gcongr

theorem refine_ok {z : Wt n} {v : Config K r n} {U : ℕ}
    (g : Budget D F w z v R U) :
    Likely (fun b : Bits N l =>
      let out := (refineCode J M).run ((w,b),v)
      out.1 = Layer.finish H w v ∧ out.2 ≤ bill M n r h l k U) (digitRisk n r N) := by
  obtain ⟨hz,he⟩ := blank_ok v
  have ho : Ordered D F w (blank v).cfg := he.symm ▸ g.initial
  obtain ⟨u,_,hu,hh⟩ := repeat_ok J H M hz ho g.integral g.common g.full
  rw [he] at hu hh
  apply hh.map
  rintro b ⟨ha,hb⟩
  obtain ⟨h₁,h₂⟩ := (load J.trees.pos J.trees.size).spec v
  obtain ⟨h₃,h₄⟩ := (unload M J.trees.pos J.trees.size).spec u
  rw [blank_fund,add_zero] at hb
  have h₅ := work_le (h := h) (l := l) (k := k) H M g
  have hx := convert_ok ⟨h₁,h₂⟩ ha (le_of_add_le_left hb) ⟨h₃,h₄⟩
  refine ⟨hx.1.trans hu.symm,hx.2.trans ?_⟩
  unfold bill
  omega

end WLMI.Rapid
end

/-! # Signed binary refinement using one shared random tape -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}
variable (J : Kit K r n N h k l) {z : Desk K r n}
  {b₀ b₁ : ℕ} (H : Fast.TreeCost K (Fin r) r b₀ b₁)
variable (M : MM.Shapes)
variable (A : Normalize.Builder K r n m) {a : ℝ} {g : ℕ}

def toRaw : Build K (fun z : Stage K r n × Bits N l =>
    ((z.1.2.1.1,z.2),z.1.2.2)) 40 := by apply Build.limit; scalar; decide

def digitCmd (f : Cmd K (Raw K r n N l) (Config K r n)) :
    Trial K N l (Stage K r n) (Stage K r n) :=
  .pair (.seq (.atom .fst) (.atom .fst))
    (.pair (.seq (.atom .fst) (.seq (.atom .snd) (.atom .fst)))
      (.seq toRaw.program f))

theorem digit_cmd (f : Cmd K (Raw K r n N l) (Config K r n)) (a : ℝ) (p : Prices n)
    (V y : Config K r n) {t c : ℕ}
    (h : Likely (fun b : Bits N l => let u := f.run ((p.1,b),V)
      u.1 = y ∧ u.2 ≤ t) c) : Follows (digitCmd f) (a,p,V) (a,p,y) (60+t) c := by
  apply h.map
  rintro b ⟨he,ht⟩
  obtain ⟨ha,hb⟩ := (toRaw (K := K)).spec ((a,p,V),b)
  simp only [digitCmd,Cmd.run,addCost,Atom.ticks,ha,he]
  exact ⟨trivial,by omega⟩

def applyDigit : Trial K N l (Stage K r n) (Stage K r n) := digitCmd (refineCode J M)

def unitCost (n r m h l k : ℕ) :=
  500+r*60+n*250+m+bill M n r h l k (5*r)

theorem digit_ok {z : Wt n} {V : Config K r n} {p : Prices n}
    (hv : Budget D F p.1 z V R (5*r)) (hc : Rounded a w g p) :
    ∃ y, StageOK D F w a g y ∧
      Follows (applyDigit J M) (a,p,V) y (60+bill M n r h l k (5*r)) (digitRisk n r N) := by
  let H := Fast.heap K J.trees.pos
  let y := Layer.finish H p.1 V
  obtain ⟨ho,hf,_⟩ := digit H hv
  refine ⟨(a,p,y),⟨rfl,hc,ho,hf⟩,?_⟩
  exact digit_cmd (refineCode J M) a p V y (refine_ok J H M hv)

def initial : Trial K N l (Signed K r n) (Stage K r n) :=
  LV.chain (pureCmd seedCode.program) (applyDigit J M)

def extra : Trial K N l (Stage K r n) (Stage K r n) :=
  LV.chain (pureCmd (raisedCode A).program) (applyDigit J M)

def allDigits : ℕ → Trial K N l (Signed K r n) (Stage K r n)
  | 0 => initial J M
  | g+1 => LV.chain (allDigits g) (extra J M A)

theorem first_ok (hs : Basis D F R) (hw : Within a w) :
    ∃ y, StageOK D F w a 0 y ∧
      Follows (initial J M) (a,D,F,w) y (unitCost M n r m h l k) (digitRisk n r N) := by
  obtain ⟨y,hy,hh⟩ := digit_ok J M (origin_budget hs) (startWeights hw)
  have he := (pure_follows seedCode (a,D,F,w)).chain hh
  exact ⟨y,hy,he.loosen (by unfold unitCost; omega) (by omega)⟩

theorem extra_ok {v : Stage K r n} (hv : StageOK D F w a g v) :
    ∃ y, StageOK D F w a (g+1) y ∧
      Follows (extra J M A) v y (unitCost M n r m h l k) (digitRisk n r N) := by
  obtain ⟨y,hy,hh⟩ := digit_ok J M (begin_budget A hv.coeff.next hv.ordered hv.full) hv.coeff.more
  have ht := pure_follows (N := N) (l := l) (raisedCode A) v
  rw [hv.unit] at ht
  exact ⟨y,hy,(ht.chain hh).loosen (by unfold unitCost; omega) (by omega)⟩

theorem all_ok (hs : Basis D F R) (hw : Within a w) (g : ℕ) :
    ∃ y, StageOK D F w a g y ∧
      Follows (allDigits J M A g) (a,D,F,w) y
        ((g+1)*(unitCost M n r m h l k+2)) ((g+1)*digitRisk n r N) := by
  induction g with
  | zero =>
    obtain ⟨y,hy,hh⟩ := first_ok (m := m) J M hs hw
    exact ⟨y,hy,hh.loosen (by simp) (by simp)⟩
  | succ g ih =>
    obtain ⟨v,hv,hh⟩ := ih
    obtain ⟨y,hy,hg⟩ := extra_ok J M A hv
    rw [allDigits]
    exact ⟨y,hy,(hh.chain hg).loosen (by rw [Nat.succ_mul (g+1)]; omega)
      (by rw [Nat.succ_mul (g+1)])⟩

end WLMI.Rapid
end
