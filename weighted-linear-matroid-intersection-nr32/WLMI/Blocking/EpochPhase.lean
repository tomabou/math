import WLMI.Blocking.EpochBack

/-! # Charging all searches within one blocking phase -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epoch
open Function Finset Layer Chase Flow WLMI.Ordering LV Model Model.Build Panel
open WLMI.Flag (partition untag tag Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k L T h l b₀ j₀ M χ τ : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ c' : Height (n+n)}
  {o : Perm (n+n)} {d₀ t₀ u₀ f₀ : ℕ} {z z' : Journal K n d k}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {J : Bands.Rack K n h}
variable (E : Engine J d k l b₀ j₀ M χ τ)

variable {m u t f f' : ℕ} {an : Answer n}
def cycles (n d k h l b₀ j M χ τ : ℕ) (u r r' a s f : ℕ) :=
  (r-r'+1)*perSearch n d k h l b₀ j M χ + u*perToken d k h l M χ j +
    a*removal d k h l+s*per n d k+f*paid n d k h l τ

theorem cycles_add {m₁ m₂ m₃ a₁ a₂ s s' : ℕ}
    (ht : t ≤ u) (hm : m₂+1 = m₁) (ha : m₃ ≤ m₂) (hg : a₂ ≤ a₁) :
    perSearch n d k h l b₀ j₀ M χ + t*perToken d k h l M χ j₀ +
      ((a₁-a₂)*removal d k h l + s*per n d k + f*paid n d k h l τ) +
      cycles n d k h l b₀ j₀ M χ τ (u-t) m₂ m₃ a₂ s' f' =
    cycles n d k h l b₀ j₀ M χ τ u m₁ m₃ a₁ (s+s') (f+f') := by
  unfold cycles
  conv_rhs =>
    rw [show m₁-m₃+1 = 1+(m₂-m₃+1) by omega,
      show a₁ = a₁-a₂+a₂ by omega,show u=t+(u-t) by omega]
  ring

def rounds (L T : ℕ) (m : ℕ) (u : Raw J d k l) :=
  loopRun (fun s => addCost 4 ((step E L T).run (u.1,s))) m u.2

theorem stop_run {v : Walk K n d k} {u : Raw J d k l}
    (he : ((step E L T).run u).1 = .inr v) :
    rounds E L T (m+1) u = (Option.some v,4+((step E L T).run u).2+3+1) := by
  simp only [rounds,loopRun,addCost,he]

theorem next_run {u u' : Raw J d k l}
    (he : ((step E L T).run u).1 = .inl u'.2) (hg : u.1 = u'.1) :
    rounds E L T (m+1) u = addCost (4+((step E L T).run u).2+3) (rounds E L T m u') := by
  simp only [rounds,loopRun,addCost,he]
  rw [← hg]

def PhaseTime (n d k h l b₀ j M χ τ u : ℕ) (L T : ℕ) (p q : Wt (n+n))
    (F : Frame K n (n+n)) (d₀ : ℕ) (F' : Frame K n (n+n)) (f : ℕ) :=
  cycles n d k h l b₀ j M χ τ u (defect F.1) (defect F'.1) (alive L F.2.2.2.2)
    (allPivots L T p q u F d₀) f

theorem cycles_stop {m₁ : ℕ} (ht : t ≤ u) (hs : Survive L c c') :
    perSearch n d k h l b₀ j₀ M χ + t*perToken d k h l M χ j₀ +
      back n d k h l τ L c c' 0 f ≤
    cycles n d k h l b₀ j₀ M χ τ u m₁ m₁ (alive L c) 0 f := by
  unfold back cycles
  have ha : (gone L c c').length ≤ alive L c := by have := gone_length hs; omega
  simp only [Nat.sub_self,zero_add,one_mul]
  have := Nat.mul_le_mul_right (perToken d k h l M χ j₀) ht
  have := Nat.mul_le_mul_right (removal d k h l) ha
  omega

theorem cycles_next {m₁ m₂ m₃ s s' : ℕ}
    (ht : t ≤ u) (hm : m₂+1 = m₁) (ha : m₃ ≤ m₂) (hg : Survive L c c') :
    perSearch n d k h l b₀ j₀ M χ + t*perToken d k h l M χ j₀ +
      back n d k h l τ L c c' s f +
      cycles n d k h l b₀ j₀ M χ τ (u-t) m₂ m₃ (alive L c') s' f' =
    cycles n d k h l b₀ j₀ M χ τ u m₁ m₃ (alive L c) (s+s') (f+f') := by
  unfold back
  have := gone_length hg
  rw [show (gone L c c').length = alive L c - alive L c' by omega]
  exact cycles_add ht hm ha (by omega)

end WLMI.Epoch
end

/-! # One coin table suffices for the entire blocking search -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epoch
open Function Finset Layer Chase Flow WLMI.Ordering LV Model Model.Build Panel
open WLMI.Flag (partition untag tag Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k L T h l b₀ j₀ M χ τ : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ c' : Height (n+n)}
  {o : Perm (n+n)} {d₀ t₀ u₀ f₀ : ℕ} {z z' : Journal K n d k}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {J : Bands.Rack K n h}
variable (E : Engine J d k l b₀ j₀ M χ τ)

variable {m u t f f' : ℕ}

set_option maxHeartbeats 800000 in
theorem rounds_ok (hl : 0 < L) (ho : Ranked o p c₀ (fun _ => True)) (α : Weave.Good K l)
    (hv : Within z F p L T) (hc : Survive L c₀ F.2.2.2.2)
    (hr : Running D (partition K n) p q L T (F,d₀,none))
    (hu : remaining L (F,d₀,none) < u) (hm : u ≤ m)
    (hd : span z+2*allPivots L T p q u F d₀ ≤ d) :
    ∃ F' z' f, Within z' F' p L T ∧ Writes z z' (allPivots L T p q u F d₀) f ∧
      loop (advance L T p q) u (F,d₀,none) = Option.some F' ∧ defect F'.1 ≤ defect F.1 ∧
      Likely (fun w => let out := rounds E L T m (raw J α.val p q L c₀ o w F z d₀)
        out.1 = Option.some (small p F',z') ∧
        out.2 ≤ PhaseTime n d k h l b₀ j₀ M χ τ u L T p q F d₀ F' f) (m*risk n j₀) := by
  induction m generalizing z F d₀ u with
  | zero => omega
  | succ m ih =>
    rcases F with ⟨S,⟨x,y⟩,a,b,c⟩
    obtain ⟨t,an,z',f,hpos,g,hz,hf,hs,gl⟩ := step_ok E hl hv hc ho hr hu hd α
    let F' := (post S x y T an).1
    have ht := g.le
    let F : Frame K n (n+n) := (S,(x,y),a,b,c)
    by_cases ha : an.2.2 = []
    · obtain ⟨eq,hp⟩ := g.stop ha
      have he : F' = startFrame S x y an := by simp [F',post,ha,rewind]
      have hn : allPivots L T p q u F d₀ = 0 := hp
      have hh : F'.1 = S := by rw [he]; rfl
      refine ⟨F',z',f,hz,?_,by rw [he]; exact eq,by rw [hh],?_⟩
      · rw [hn]; rw [ha,List.length_nil] at hf; exact hf
      apply Likely.loosen (a:=risk n j₀) _ (by rw [Nat.succ_mul]; omega)
      apply gl.map
      intro w hw
      have hh₀ := hw.1
      rw [dispatch,ite_eq_left ha] at hh₀
      dsimp only
      rw [stop_run E hh₀]
      refine ⟨rfl,?_⟩
      change 4+_+3+1 ≤ PhaseTime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F d₀ F' f
      unfold PhaseTime
      rw [hh,hn]
      have hw₀ := hw.2
      rw [ha,List.length_nil] at hw₀
      exact le_trans (by omega) (hw₀.trans (cycles_stop ht hs))
    · obtain ⟨hr',hu',eq,hp,hg⟩ := g.go ha
      have hn : allPivots L T p q u F d₀ =
          an.2.2.length + allPivots L T p q (u-t) F' an.2.1 := hp
      have hd' : span z'+2*allPivots L T p q (u-t) F' an.2.1 ≤ d := by
        rw [hf.span]
        change span z+2*allPivots L T p q u F d₀ ≤ d at hd
        rw [hn] at hd; omega
      obtain ⟨W,z'',f',hv',hf',eq',hb,gl'⟩ := ih (F:=F') (d₀:=an.2.1) hz (hc.trans hs)
        hr' hu' (by omega) hd'
      refine ⟨W,z'',f+f',hv',?_,eq.trans eq',hb.trans (Nat.le_of_succ_le (le_of_eq hg)),?_⟩
      · rw [hn]; exact hf.trans hf'
      rw [Nat.succ_mul,add_comm (m*_)]
      apply (gl.and gl').map
      intro w hw
      let u' := raw J α.val p q L c₀ o w F' z' an.2.1
      have hh₀ := hw.1.1
      rw [dispatch,ite_eq_right ha] at hh₀
      dsimp only
      rw [next_run E (u':=u') hh₀ rfl]
      refine ⟨hw.2.1,?_⟩
      change 4+_+3+(rounds E L T m u').2 ≤ PhaseTime _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F d₀ W _
      unfold PhaseTime
      rw [hn,← cycles_next (t:=t) (m₂:=defect F'.1) (c':=F'.2.2.2.2) ht hg hb hs]
      exact Nat.add_le_add (le_trans (by omega) hw.1.2) hw.2.2

end WLMI.Epoch
end

/-! # Preparing the phase order, empty journal and initial sketch -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epoch
open Function Finset Layer Chase Flow WLMI.Ordering LV Model Model.Build Panel
open WLMI.Flag (partition untag tag Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k L T h l b₀ j₀ M χ τ : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ c' : Height (n+n)}
  {o : Perm (n+n)} {d₀ t₀ u₀ f₀ : ℕ} {z z' : Journal K n d k}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {J : Bands.Rack K n h}
variable (E : Engine J d k l b₀ j₀ M χ τ)
variable {A A' : Base K n d} {s s' f : ℕ}

abbrev Station (K : Type) (n d : ℕ) := Portal.Header n × Base K n d × ℕ
abbrev Launch (K : Type) (n d l : ℕ) := Alphabet K l × Wt (n+n) × Station K n d × Bits (n+n) l
def station (p : Wt (n+n)) (F : Frame K n (n+n)) (A : Base K n d) (s : ℕ) : Station K n d :=
  (small p F,A,s)
def beginAt (k : ℕ) (A : Base K n d) (s : ℕ) : Journal K n d k :=
  (Panel.empty k A,s,0)
def bound (n : ℕ) := Layer.floor n (n+n)
def steps (n : ℕ) := Layer.limit n (n+n)
theorem pos (n : ℕ) : 0 < bound n := by unfold bound Layer.floor; omega

def ranker (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (v : Portal.Header n) :=
  arrange (byRank (K:=K)) (show 0 < n+n by omega) (v.cost,v.c)

def first (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (k : ℕ) (u : Launch K n d l) :
    Facts K n l × Walk K n d k :=
  let v := u.2.2.1
  ((u.1,u.2.1,v.1.c,ranker K hn v.1,u.2.2.2),v.1,beginAt k v.2.1 v.2.2)

def firstFee (n d k h : ℕ) := 8000*(h+1)*(n+1)+100*(k+1)*(d+k+1)

def firstCode (hn : 0 < n) (hh : n+n ≤ 2^h) : Build K (first K hn k (d:=d) (l:=l))
    (firstFee n d k h) := by
  let r : Build K (ranker (n:=n) K hn) (7000*(h+1)*(n+1)) := by
    apply Build.limit
    · exact (pair (atom .snd).proj₂.proj₂
        (atom .snd).proj₂.proj₁.proj₂.proj₂).seq (arrangeCode byRank _)
    · have he : levels (n+n) ≤ h := Nat.clog_le_of_le_pow hh
      apply le_trans (b:=20+3300*(h+1)*(n+n))
      · gcongr; decide
      · ring_nf; omega
  apply Build.limit
  · unfold first
    apply pair
    · apply pair (atom .fst)
      apply pair (atom .snd).proj₁
      apply pair
      · unfold Portal.Header.c; scalar
      · exact pair ((atom .snd).proj₂.proj₁.proj₁.seq r) (atom .snd).proj₂.proj₂
    · exact pair (atom .snd).proj₂.proj₁.proj₁
        (pair ((atom .snd).proj₂.proj₁.proj₂.proj₁.seq emptyCode)
          (pair (atom .snd).proj₂.proj₁.proj₂.proj₂ (atom .nzero)))
  · unfold firstFee; ring_nf; omega

def start (J : Bands.Rack K n h) (hn : 0 < n) (k : ℕ) (u : Launch K n d l) : Raw J d k l :=
  let v := first K hn k u
  (v.1,stored J (bound n) v.1.2.2.2.1 v.1.2.2.2.2 v.2 1)

def setup (n d k h l : ℕ) := firstFee n d k h + 200 + reload n d k h l
def startCode (J : Bands.Rack K n h) (hn : 0 < n) (hh : n+n ≤ 2^h) :
    Build K (start J hn k (d:=d) (l:=l)) (setup n d k h l) := by
  apply Build.limit
  · apply Build.seq (p:=firstCode (K:=K) (k:=k) hn hh)
      (g:=fun v : Facts K n l × Walk K n d k =>
        (v.1,stored J (bound n) v.1.2.2.2.1 v.1.2.2.2.2 v.2 1))
    exact pair (atom .fst) (pair (atom .snd) (pair (atom .oneNat)
      ((pair (atom .fst).proj₂.proj₂.proj₂.proj₂
        (pair (atom .fst).proj₂.proj₂.proj₂.proj₁ (atom .snd))).seq (freshCode J (bound n)))))
  · unfold setup; omega

def savePhase (H : Press K l n d k τ) (u : Alphabet K l × Walk K n d k) : Station K n d :=
  (u.2.1,flush H u.1 u.2.2.B u.2.2.s,u.2.2.s+(k+k))
def savePhaseCode (H : Press K l n d k τ) : Build K (savePhase H) (65+flushFee n d k τ) := by
  apply Build.limit
  · unfold savePhase
    exact pair (atom .snd).proj₁ (pair
      ((pair (atom .fst) (pair (atom .snd).proj₂.proj₁
        (atom .snd).proj₂.proj₂.proj₁)).seq (flushCode H))
      (nadd (atom .snd).proj₂.proj₂.proj₁ (natural _)))
  · omega

/-- Do not write past the allocated coordinates. If the guard fails, keep
the previous base and drop the pending records. -/
def close (H : Press K l n d k τ) (u : Alphabet K l × Walk K n d k) : Station K n d :=
  if decide (u.2.2.s+(k+k) ≤ d) then savePhase H u else (u.2.1,u.2.2.B.1,u.2.2.s)

def closeCode (H : Press K l n d k τ) : Build K (close H) (100+flushFee n d k τ) := by
  apply Build.limit
  · unfold close Journal.B Journal.s
    apply Build.branch
    · exact natLE (nadd (atom .snd).proj₂.proj₂.proj₁ (natural _)) (natural _)
    · exact savePhaseCode H
    · scalar
  · rw [max_eq_left (by omega)]; omega

end WLMI.Epoch
end

/-! # Blocking command with both end effects charged -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Epoch
open Function Finset Layer Chase Flow WLMI.Ordering LV Model Model.Build Panel
open WLMI.Flag (partition untag tag Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k L T h l b₀ j₀ M χ τ : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c c₀ c' : Height (n+n)}
  {o : Perm (n+n)} {d₀ t₀ u₀ f₀ : ℕ} {z z' : Journal K n d k}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {J : Bands.Rack K n h}
variable (E : Engine J d k l b₀ j₀ M χ τ)
variable {A A' : Base K n d} {s s' f : ℕ}

section Generic
variable {X Y Z V A : Type}

def rep (m : ℕ) (p : Cmd K (X × Y) (Y ⊕ Z)) : Cmd K (X × Y) (Option Z) :=
  .repeatUntil m (.atom .snd)
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) p)
def readBack (m : ℕ) (p : Cmd K (X × Z × Y) ((Z × Y) ⊕ Z)) :
    Cmd K (X × Z × Y) Z :=
  .option (rep m p) (.seq (.atom .snd) (.atom .fst)) (.atom .snd)

theorem rep_eq (m : ℕ) (p : Cmd K (X × Y) (Y ⊕ Z)) (x : X × Y) :
    (rep m p).run x = addCost 2 (loopRun (fun s => addCost 4 (p.run (x.1,s))) m x.2) := by
  simp only [rep,Cmd.run,Atom.ticks]
  rfl

theorem readBack_eq {m : ℕ} {p : Cmd K (X × Z × Y) ((Z × Y) ⊕ Z)}
    {x : X × Z × Y} {z : Z}
    (he : (loopRun (fun s => addCost 4 (p.run (x.1,s))) m x.2).1 = Option.some z) :
    (readBack m p).run x = (z,(loopRun (fun s => addCost 4 (p.run (x.1,s))) m x.2).2 + 5) := by
  simp only [addCost] at he
  simp only [readBack,Cmd.run,rep_eq,addCost,Atom.ticks,he]
  congr 1; omega

theorem together {b c t : ℕ} {f : A × X → Y} {g : A × Z → V}
    (a : Build K f b) (p : Cmd K Y Z) (e : Build K g c) (x : A × X) {z : Z}
    (he : p.run (f x) = (z,t+5)) :
    let d := Cmd.seq (.pair (.atom .fst) (.seq a.program p)) e.program
    (d.run x).1 = g (x.1,z) ∧ (d.run x).2 ≤ 100+b+c+t := by
  simp only [Cmd.run,Atom.ticks,addCost,(a.spec x).1,he]
  have := (a.spec x).2; have := (e.spec (x.1,z)).2
  exact ⟨(e.spec (x.1,z)).1,by omega⟩

end Generic

def run (T : ℕ) : Cmd K (Raw J d k l) (Walk K n d k) :=
  readBack (steps n) (step E (bound n) T)

theorem run_ok {u : Raw J d k l} {v : Walk K n d k}
    (hv : (rounds E (bound n) T (steps n) u).1 = Option.some v) :
    (run E T).run u = (v,(rounds E (bound n) T (steps n) u).2+5) :=
  readBack_eq (x:=u) (m:=steps n) (p:=step E (bound n) T) hv

def phase (T : ℕ) : Cmd K (Launch K n d l) (Station K n d) :=
  .seq (.pair (.atom .fst) (.seq (startCode J E.hn E.hh).program (run E T))) (closeCode E.press).program

def baseCharge (n d k h l τ : ℕ) := 200+setup n d k h l+flushFee n d k τ

theorem phase_run {u : Launch K n d l} {v : Walk K n d k}
    (hv : (rounds E (bound n) T (steps n) (start J E.hn k u)).1 = Option.some v) :
    ((phase E T).run u).1 = close E.press (u.1,v) ∧
      ((phase E T).run u).2 ≤ baseCharge n d k h l τ+
        (rounds E (bound n) T (steps n) (start J E.hn k u)).2 := by
  obtain ⟨he,ht⟩ := together (startCode J E.hn E.hh) (run E T)
    (closeCode E.press) u (run_ok E hv)
  exact ⟨he,ht.trans (by unfold baseCharge; omega)⟩

def charge (n d k h l b₀ j M χ τ : ℕ) (r r' a f : ℕ) :=
  baseCharge n d k h l τ+
    cycles n d k h l b₀ j M χ τ (steps n) r r' (n+n) a f

def bad (n j : ℕ) := steps n*risk n j

theorem phase_ok (α : Weave.Good K l) (hs : Start D (partition K n) p q T F)
    (hb : F.1.2.1 = partition K n) (ha : Stored A F.1) (hx : Space A s)
    (hd : s+2*Layer.count T p q F+(k+k) ≤ d) :
    let V := Layer.block T p q F
    let a := Layer.count T p q F
    ∃ A' s' f, Stored A' V.1 ∧ Space A' s' ∧ V.1.2.1 = partition K n ∧
      s' ≤ s+2*a+(k+k) ∧ k*f ≤ a ∧ defect V.1 ≤ defect F.1 ∧
      Likely (fun w => let v := (phase E T).run (α.val,q,station p F A s,w)
        v.1 = station p V A' s' ∧ v.2 ≤
          charge n d k h l b₀ j₀ M χ τ (defect F.1) (defect V.1) a f) (bad n j₀) := by
  let L := bound n
  let m := steps n
  let z := beginAt k A s
  let o := ranker K E.hn (small p F)
  have ho : Ranked o p F.2.2.2.2 (fun _ => True) := ranked (K:=K) _ _ _ _
  have hr : remaining L (F,1,none) < m := by
    dsimp only [remaining,depth,m,steps,Layer.limit]
    have := live_le L F.2.2.1 F.2.2.2.2
    omega
  have hz : Within z F p L T := ⟨E.hk,hb,hx,ha.empty hs.valid hs.good (pos n)⟩
  have he : span z = s := by simp [span,z,beginAt,Journal.s,Journal.count]
  have hp : allPivots L T p q m F 1 = Layer.count T p q F := rfl
  obtain ⟨V,z',f,hv,hf,eq,hs',g⟩ := rounds_ok E (pos n) ho α hz (Survive.refl _ _)
    hs.running hr le_rfl (by rw [he,hp]; omega)
  have hh : Layer.block T p q F = V := by unfold Layer.block; erw [eq]; rfl
  have hr' := hf.span
  rw [he,hp] at hr'
  unfold span at hr'
  have hl : z'.s+(k+k) ≤ d := by omega
  obtain ⟨h₁,h₂⟩ := save_ok hv.ready hv.room hl
  dsimp only
  rw [hh]
  refine ⟨_,_,f,h₁,h₂,hv.part,by omega,?_,hs',g.map ?_⟩
  · have hu := hf.balance
    rw [hp,show z.count = 0 from rfl] at hu; omega
  · intro w hw
    let u : Launch K n d l := (α.val,q,station p F A s,w)
    obtain ⟨hu,ht⟩ := phase_run E (T:=T) (u:=u) (v:=(small p V,z')) hw.1
    refine ⟨hu.trans ?_,ht.trans (Nat.add_le_add_left (hw.2.trans ?_) _)⟩
    · change close E.press (α.val,small p V,z') = _
      unfold close
      simp only [hl,decide_true,ite_true,savePhase,flush_ok E.press α]
      rfl
    · unfold PhaseTime cycles
      rw [hp]
      have hg : alive (bound n) F.2.2.2.2 ≤ n+n := by
        simpa [alive] using card_le_univ (univ.filter fun e => bound n ≤ F.2.2.2.2 e)
      gcongr

end WLMI.Epoch
end
