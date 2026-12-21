import WLMI.Weights.TicketCost

/-! # Compiling the sparse growth loop -/
noncomputable section
namespace WLMI.Ball
open Model Model.Build
variable {K X : Type} [Field K] [DecidableEq K] {m n t a c b : ℕ}
variable (B : Book K m n t a) (T : Line K m n c b)

abbrev Attach := Neighbors m n × B.Data × Front T × Stars m n × Fin m × Mark m n

def attachCode : Build K (fun z : Attach B T =>
    attach B T z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) (220+a) := by
  apply Build.limit
  · let q := atom (.snd (X:=Neighbors m n)
      (Y:=B.Data × Front T × Stars m n × Fin m × Mark m n)) (K:=K)
    let e := q.proj₂.proj₂.proj₂
    let g := (pair q.proj₁ (pair e.proj₁ (Build.some e.proj₂))).seq B.change
    exact pair (pair g q.proj₂.proj₂.proj₁)
      (pair q.proj₂.proj₁ (pair q.proj₁ (Build.read (atom .fst) e.proj₁)))
  · omega

def restCode : Build K (fun z : T.Data × B.Data × List (Fin m) => rest B T z.1 z.2.1 z.2.2)
    100 := by
  apply Build.limit
  · unfold rest; chrom
    exact atom .emptyList
  · decide

abbrev Enter := Context T × B.Data × List (Fin m)
abbrev Check := Enter B T × Fin m × List (Fin m)
def checkCode : Build K (fun z : Check B T =>
    if (B.get z.1.2.1 z.2.1).isSome then rest B T z.1.1.2 z.1.2.1 z.2.2
    else attach B T z.1.1.1.2.1 z.1.2.1 (z.1.1.2,0) (Option.some z.2.1,0,1,z.2.2)
      z.2.1 (blank n z.2.1)) (1000+2*a) := by
  apply Build.limit
  · apply Build.branch
    · apply present
      apply Build.seq (q:=B.peek) (f:=fun z : Check B T => (z.1.2.1,z.2.1)); chrom
    · apply Build.seq (q:=restCode B T) (f:=fun z : Check B T => (z.1.1.2,z.1.2.1,z.2.2)); chrom
    · apply Build.seq (q:=attachCode B T) (f:=fun z : Check B T =>
        (z.1.1.1.2.1,z.1.2.1,(z.1.1.2,0),(Option.some z.2.1,0,1,z.2.2),z.2.1,blank n z.2.1))
      unfold blank; chrom
      exact atom .emptyList
  · omega

def enterCode : Build K (fun z : Enter B T => enter B T z.1 z.2.1 z.2.2) (1100+2*a) := by
  apply Build.limit
  · apply (casesO (p:=fun z : Enter B T => pop z.2.2)
      (f:=fun z => Sum.inr z.2.1) (g:=fun z y => Sum.inl
        (if (B.get z.2.1 y.1).isSome then rest B T z.1.2 z.2.1 y.2
         else attach B T z.1.1.2.1 z.2.1 (z.1.2,0) (Option.some y.1,0,1,y.2)
          y.1 (blank n y.1)))
      (uncons (atom .snd).proj₂) (Build.right (atom .snd).proj₁) (Build.left (checkCode B T))).equal
    intro z; unfold enter; cases z.2.2 <;> rfl
  · omega

abbrev Act := Context T × Cursor B T
abbrev Decide := Act B T × Key × Event m n

def decideGrow (z : Decide B T) :=
  let y := z.1.2
  let Z := z.1.1
  let s := y.1.2
  let q := y.2.1
  let x := z.2
  let V' := s.2.2.1 + (real x.1-s.2.1)*q.2
  if q.2 ≤ Z.1.2.2*V' then rest B T Z.2 y.1.1 s.2.2.2
  else attach B T Z.1.2.1 y.1.1 q (s.1,real x.1,V',s.2.2.2) x.2.1 x.2.2

def decideCode : Build K (decideGrow B T) (1200+a) := by
  apply Build.limit
  · unfold decideGrow
    apply Build.cond
    · chrom
    · apply Build.seq (q:=restCode B T) (f:=fun z : Decide B T =>
        (z.1.1.2,z.1.2.1.1,z.1.2.1.2.2.2.2)); chrom
    · apply Build.seq (q:=attachCode B T) (f:=fun z : Decide B T =>
        (z.1.1.1.2.1,z.1.2.1.1,z.1.2.2.1,(z.1.2.1.2.1,real z.2.1,
        z.1.2.1.2.2.2.1+(real z.2.1-z.1.2.1.2.2.1)*z.1.2.2.1.2,z.1.2.1.2.2.2.2),
        z.2.2.1,z.2.2.2))
      chrom
  · omega

def growCode : Build K (fun z : Act B T => grow B T z.1 z.2) (1400+a) := by
  apply Build.limit
  · apply (casesO (p:=fun z : Act B T => T.win z.2.2.1.1)
      (f:=fun z => rest B T z.1.2 z.2.1.1 z.2.1.2.2.2.2) (g:=fun z x => decideGrow B T (z,x))
      ((atom .snd).proj₂.proj₁.proj₁.seq T.best) ((pair (atom .fst).proj₂
        (pair (atom .snd).proj₁.proj₁ (atom .snd).proj₁.proj₂.proj₂.proj₂.proj₂)).seq
           (restCode B T)) (decideCode B T)).equal
    intro z; simp only [grow]; cases T.win z.2.2.1.1 <;> rfl
  · omega

def freshStepCode : Build K (fun z : Act B T => freshStep B T z.1 z.2) (1700+2*a) := by
  apply Build.limit
  · exact branch (present (atom .snd).proj₁.proj₂.proj₁) (Build.left (growCode B T))
      ((pair (atom .fst) (pair (atom .snd).proj₁.proj₁
        (atom .snd).proj₁.proj₂.proj₂.proj₂.proj₂)).seq (enterCode B T))
  · omega

def actionCode : Build K (fun z : Act B T => action B T z.1 z.2) (7200+6*a+b) := by
  apply Build.limit
  · apply (casesO (p:=fun z : Act B T => pop z.2.2.2.2)
      (f:=fun z => freshStep B T z.1 z.2)
      (g:=fun z p => Sum.inl (change B T z.1.1.1 z.2 p.1 p.2))
      (uncons (atom .snd).proj₂.proj₂.proj₂) (freshStepCode B T)
      (Build.left ((pair (atom .fst).proj₁.proj₁.proj₁
        (pair (atom .fst).proj₂ (atom .snd))).seq (changeCode B T)))).equal
    intro z; unfold action; cases z.2.2.2.2 <;> rfl
  · omega

def emptyBook : Build K (fun _ : X => B.load (Ball.empty m n)) (1+m*5+t) :=
  (table (atom .nil)).seq B.make

def startCode : Build K (start B T) (150+30*m+t) := by
  apply Build.limit
  · exact (pair (atom .snd) (pair (emptyBook B) enumerateCode)).seq (restCode B T)
  · omega

def initCode : Build K (init T) (10+5*n+c) := by
  apply Build.limit
  · exact pair (atom .copy) ((table (atom .nil)).seq T.make)
  · omega

def partitionCode : Build K (partition B T)
    (100000*(m+n+1)*(a+b+1)+2*t+c) := by
  apply Build.limit
  · let r := bounded (g:=action B T) (fuel m n) (startCode B T) (actionCode B T)
    exact (initCode T).seq ((getD r (emptyBook B)).seq B.unload)
  · unfold fuel; ring_nf; omega

structure Engine (K : Type) [Field K] [DecidableEq K] (m n k : ℕ) where
  split : Supply m n → Labels m n
  code : Build K split (40000000*(m+n+1)*(k+1))
  proof : ∀ {G : Graph m n} {w u : Wt n} {h R}, Rate m u h R →
    Done G w u h R (split ((G,w,u),incident G,R))

def engine (k : ℕ) (hm : 0 < m) (hn : 0 < n) (hm' : m ≤ 2^k) (hn' : n ≤ 2^k) :
    Engine K m n k :=
  let B : Book K m n (100*(k+1)*m) (100*(k+1)) := Buffer.balanced k hm hm'
  let T : Line K m n (200*(k+1)*n) (200*(k+1)) := Fast.selector k hn hn'
  ⟨partition B T,(partitionCode B T).limit (by ring_nf; omega),partition_ok B T⟩

end WLMI.Ball
end

/-! # A short closed walk witnessing a large residual -/
noncomputable section
namespace WLMI.Ball
open Finset Function
variable {m n : ℕ} {G : Graph m n} {w u : Wt n} {h R : ℝ}
  {f : Labels m n} {e : Fin n}

def read (f : Labels m n) (i : Fin m) := (f i).getD (blank n i)
def coord (f : Labels m n) : Wt m := fun i => (read f i).2.2.1
def trail (f : Labels m n) (i : Fin m) : Path n := (read f i).2.2.2
def same (G : Graph m n) (f : Labels m n) (e : Fin n) :=
  decide ((read f (G e).1).1 = (read f (G e).2).1)
def score (G : Graph m n) (w u : Wt n) (f : Labels m n) (h : ℝ) (e : Fin n) :=
  if same G f e && decide (u e ≤ h) then |gap G w (coord f) e| else 0

def bidFor (s : Wt n) (e : Fin n) : Cand (Fin n) := some (price (-s e),e)
def biggest (i : Fin n) (s : Wt n) := ((scan (bidFor s)).getD (0,i)).2

theorem biggest_ok (i : Fin n) (s : Wt n) (e : Fin n) : s e ≤ s (biggest i s) := by
  obtain ⟨u,hu,hl⟩ := scan_le (f:=bidFor s) (i:=e) (z:=(price (-s e),e)) rfl
  obtain ⟨j,hj⟩ := scan_mem hu
  unfold bidFor at hj
  cases hj
  rw [biggest,hu]; exact neg_le_neg_iff.mp (real_mono hl)

theorem Done.atIndex (hf : Done G w u h R f) (i : Fin m) : f i = some (read f i) := by
  unfold read
  cases hi : f i with
  | none => exact False.elim (List.not_mem_nil (hf.1 i hi))
  | some x => rfl

theorem Done.trail_le (hf : Done G w u h R f) (i : Fin m) : (trail f i).length ≤ m :=
  (hf.2.forest.length (hf.atIndex i)).le.trans (count_le f)

theorem Done.cost (hf : Done G w u h R f) (i : Fin m) : total u (trail f i) ≤ h :=
  (hf.2.forest.reach (hf.atIndex i)).dist.trans_le (hf.2.forest.bound (hf.atIndex i))

theorem Done.coord_le (hf : Done G w u h R f) {A : ℝ} (ha : 0 ≤ A)
    (hw : ∀ e, |w e| ≤ A) (i : Fin m) : |coord f i| ≤ m*A :=
  (hf.2.forest.reach (hf.atIndex i)).signed.trans ((total_le (u:=fun e => |w e|)
    (l:=trail f i) (fun e _ => hw e)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf.trail_le i)) ha))

def factor (m : ℕ) : ℝ := 2*m+2
def circuit (G : Graph m n) (f : Labels m n) (e : Fin n) :=
  e :: (trail f (G e).1 ++ trail f (G e).2)

theorem Done.witness (hf : Done G w u h R f) (hs : 0 < score G w u f h e) :
    u e ≤ h ∧ ∀ x : Wt m, ∃ j ∈ circuit G f e,
      score G w u f h e / factor m < |gap G w x j| := by
  have hc : same G f e = true ∧ u e ≤ h := by
    unfold score at hs
    split at hs
    · rename_i hh; simpa using hh
    · exact False.elim (lt_irrefl 0 hs)
  refine ⟨hc.2,?_⟩
  rw [score,hc.1,decide_eq_true hc.2] at hs ⊢
  simp only [Bool.and_self,ite_true] at hs ⊢
  have he := of_decide_eq_true hc.1
  intro x
  let v := fun j => |gap G w x j|
  let a := |gap G w (coord f) e| / factor m
  have hd : 0 < factor m := by unfold factor; positivity
  have ha : 0 < a := div_pos hs hd
  by_contra! hn
  have hb (i : Fin m) (hl : i = (G e).1 ∨ i = (G e).2) :
      |coord f i - (x i - x (read f i).1)| ≤ m*a := by
    have hu : total v (trail f i) ≤ (trail f i).length*a :=
      total_le fun j hj => hn j (by simp only [circuit,List.mem_cons,List.mem_append]; grind)
    exact ((hf.2.forest.reach (hf.atIndex i)).test x).trans (hu.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf.trail_le i)) ha.le))
  have h₁ := abs_le.mp (hb (G e).1 (.inl rfl))
  have h₂ := abs_le.mp (hb (G e).2 (.inr rfl))
  rw [he] at h₁
  have h₃ : |gap G w x e| ≤ a := hn e (by simp [circuit])
  have hi : |gap G w (coord f) e| ≤ (2*m+1)*a := by
    have hl := abs_le.mp h₃
    unfold gap at *
    rw [abs_le]; constructor <;> linarith only [h₁,h₂,hl]
  have ht : factor m * a = |gap G w (coord f) e| := mul_div_cancel₀ _ hd.ne'
  unfold factor at ht
  linarith only [ht,hi,ha]

theorem Done.sum (hf : Done G w u h R f) (hs : 0 < score G w u f h e) :
    total u (circuit G f e) ≤ 3*h := by
  have ht := hf.cost (G e).1
  have hu := hf.cost (G e).2
  rw [circuit,total_cons]
  simp only [total,List.map_append,List.sum_append] at ht hu ⊢
  linarith [(hf.witness hs).1]

def misses (G : Graph m n) (w : Wt n) (x : Wt m) (d : ℝ) :=
  univ.filter fun e => d < |gap G w x e|

theorem Done.misses_le (hf : Done G w u h R f) (hu : ∀ i, 0 ≤ u i) (hh : 0 < h)
    (i : Fin n) :
    let d := score G w u f h (biggest i (score G w u f h))
    ((misses G w (coord f) d).card:ℝ) ≤ R * stock m u + (∑ e, u e) / h := by
  intro d
  have he := hf.2.paid
  simp only [Nat.cast_zero,mul_zero,add_zero] at he
  apply le_trans _ (add_le_add he le_rfl)
  rw [fees,sum_div,← sum_add_distrib,misses]
  rw [← show (∑ _e ∈ univ.filter fun e => d < |gap G w (coord f) e|, (1:ℝ)) =
    ((univ.filter fun e => d < |gap G w (coord f) e|).card:ℝ) by simp,sum_filter]
  apply sum_le_sum
  intro e _
  have hp := div_nonneg (hu e) hh.le
  have hx : charge G u none f R 0 e = if same G f e then 0 else 1 := by
    rw [charge,hf.atIndex _,hf.atIndex _]
    simp only [ticketFee,same,decide_eq_true_eq]
  rw [hx]
  split
  · rename_i h'
    split
    · rename_i hy
      have ht : h < u e := by
        by_contra! ht
        have ha := biggest_ok i (score G w u f h) e
        have heq : score G w u f h e = |gap G w (coord f) e| := by simp [score,hy,ht]
        rw [heq] at ha
        exact h'.not_ge ha
      rw [zero_add]
      exact (one_le_div hh).mpr ht.le
    · linarith
  · split <;> linarith

end WLMI.Ball
end

/-! # Marking a short walk, charging every edge at most once -/
noncomputable section
namespace WLMI.Ball
open Finset Function Model
variable {K : Type} [Field K] [DecidableEq K] {n m t a : ℕ} {u : Wt n}
abbrev Mask (n : ℕ) := Fin n → Bool
abbrev Signal (n : ℕ) := Path n × Path n

def light (p : Mask n) (l : Path n) : Mask n :=
  l.foldl (fun p i => update p i true) p

theorem light_iff (p : Mask n) (l : Path n) (i : Fin n) :
    light p l i = true ↔ p i = true ∨ i ∈ l := by
  induction l generalizing p with
  | nil => simp [light]
  | cons e l ih =>
    rw [show light p (e::l) = light (update p e true) l from rfl,ih]
    by_cases h : i = e <;> simp [h]

def lit (s : Signal n) := light (light (fun _ => false) s.1) s.2

theorem lit_iff (s : Signal n) (i : Fin n) : lit s i = true ↔ i ∈ s.1 ++ s.2 := by
  simp [lit,light_iff]

def weight (u : Wt n) (p : Mask n) : Wt n :=
  fun i => u i + (if p i then u i else 0)

def load (u : Wt n) := ∑ i, u i

theorem charge_weight (hu : ∀ i, 0 ≤ u i) (s : Signal n) :
    load (weight u (lit s)) ≤ load u + total u (s.1++s.2) := by
  have hh (l : Path n) : (∑ i, if i ∈ l then u i else 0) ≤ total u l := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [total_cons]
      have he : u e = ∑ i, if i = e then u i else 0 := by simp
      apply le_trans _ (add_le_add he.ge ih)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      simp only [List.mem_cons]
      split_ifs <;> first | exact le_rfl | linarith [hu i] | grind
  unfold load weight
  rw [sum_add_distrib]
  simpa [lit_iff] using add_le_add (le_rfl : ∑ i, u i ≤ ∑ i, u i) (hh (s.1++s.2))

def fire (G : Graph m n) (f : Labels m n) (e : Fin n) (v : ℝ) : Signal n :=
  if 0 < v then (e::trail f (G e).1,trail f (G e).2) else ([],[])

variable {G : Graph m n} {w : Wt n} {f : Labels m n} {h R : ℝ}
theorem Done.short (hf : Done G w u h R f) (e : Fin n) (d : ℝ) :
    let s := fire G f e d
    s.1.length ≤ m+1 ∧ s.2.length ≤ m+1 := by
  simp only [fire]
  split
  · exact ⟨Nat.succ_le_succ (hf.trail_le _),(hf.trail_le _).trans (by omega)⟩
  · simp

theorem Done.rise (hf : Done G w u h R f) (hu : ∀ i, 0 ≤ u i) (hh : 0 ≤ h) (e : Fin n) :
    load (weight u (lit (fire G f e (score G w u f h e)))) ≤ load u + 3*h := by
  apply (charge_weight hu _).trans
  unfold fire
  split
  · rename_i hs
    exact add_le_add le_rfl (hf.sum hs)
  · simp [hh]

theorem Done.wake (hf : Done G w u h R f) {e : Fin n} (hs : 0 < score G w u f h e) (x : Wt m) :
    ∃ j, lit (fire G f e (score G w u f h e)) j = true ∧
      j ∈ misses G w x (score G w u f h e / factor m) := by
  obtain ⟨j,hj,hv⟩ := (hf.witness hs).2 x
  refine ⟨j,(lit_iff ..).mpr ?_,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  rw [fire,ite_eq_left hs]
  exact hj

variable (B : Buffer.Store K Bool n t a)

def blink (y : B.Data × Path n) : (B.Data × Path n) ⊕ B.Data :=
  match y.2 with
  | [] => .inr y.1
  | j::l => .inl (B.set y.1 j true,l)

def mark (k : ℕ) (x : B.Data) (p : Path n) :=
  (loop (blink B) (k+1) (x,p)).getD x

theorem blink_ok {l : Path n} {k : ℕ} (p : Mask n) (h : l.length ≤ k) :
    loop (blink B) (k+1) (B.load p,l) = some (B.load (light p l)) := by
  induction l generalizing k p with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      rw [loop,blink]
      simp only [B.write]
      have he := ih (k:=k) (update p i true) (by omega)
      exact he

theorem mark_ok {l : Path n} {k : ℕ} (p : Mask n) (h : l.length ≤ k) :
    mark B k (B.load p) l = B.load (light p l) := by rw [mark,blink_ok B p h]; rfl

def seen (k : ℕ) (s : Signal n) :=
  B.get (mark B k (mark B k (B.load fun _ => false) s.1) s.2)

theorem seen_ok {k : ℕ} {s : Signal n} (h : s.1.length ≤ k ∧ s.2.length ≤ k) :
    seen B k s = lit s := by
  rw [seen,mark_ok B _ h.1,mark_ok B _ h.2,B.read_all]; rfl

open Model.Build

def blinkCode : Build K (blink B) (100+a) := by
  apply Build.limit
  · apply (casesO (p:=fun z : B.Data × Path n => pop z.2)
      (f:=fun z => Sum.inr z.1) (g:=fun z p => Sum.inl (B.set z.1 p.1 true,p.2))
      (uncons (atom .snd)) (Build.right (atom .fst))
      (Build.left (pair ((pair (atom .fst).proj₁ (pair (atom .snd).proj₁ (atom .yes))).seq
        B.change) (atom .snd).proj₂))).equal
    intro z; unfold blink; cases z.2 <;> rfl
  · omega

def markCode (k : ℕ) :
    Build K (fun z : B.Data × Path n => mark B k z.1 z.2) (20+(k+1)*(110+a)) := by
  apply Build.limit
  · exact getD (bounded (f:=id) (g:=fun _ => blink B) (k+1) (atom .copy)
      ((atom .snd).seq (blinkCode B))) (atom .fst)
  · ring_nf; omega

def seenCode (k : ℕ) :
    Build K (seen B k) (1000*(n+k+1)*(a+1)+t) := by
  apply Build.limit
  · let h := (pair ((table (f:=fun _ : Signal n => fun _ : Fin n => false) (atom .no)).seq B.make)
      (atom (.fst (X:=Path n) (Y:=Path n)))).seq (markCode B k)
    exact ((pair h (atom .snd)).seq (markCode B k)).seq B.unload
  · ring_nf; omega

def weightCode : Build K (fun z : Wt n × Mask n => weight z.1 z.2) (150*(n+1)) := by
  apply Build.limit
  · unfold weight
    apply table
    apply radd
    · chrom
    · apply Build.branch <;> chrom
  · norm_num; omega

end WLMI.Ball
end
