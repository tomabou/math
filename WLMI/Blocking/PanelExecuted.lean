import WLMI.Blocking.PanelJournal

/-! # Conditional charge for a full block -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
open Model Model.Build
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {X Y : Type} {A₁ A₂ A₃ h l : ℕ}
variable {τ : ℕ} {F : Frame K n (n+n)} {st : Stack n (n+n)}
  {α : Weave.Good K l} {H : Press K l n d k τ}

abbrev Edit (n : ℕ) := Portal.Header n × Triple n (n+n) × Option (Fin n)
def reviseCode (T : ℕ) : Build K (fun z : Edit n => revise T z.1 z.2.1 z.2.2)
    (2000*(n+1)) := by
  apply Build.limit
  · unfold revise
    apply Build.share
      (f:=fun z : Edit n => Sparse.changeInfo T (z.1.1,z.1.2.1,z.1.a,z.1.b) z.2.1.1
        z.2.1.2.1 z.2.1.2.2 z.2.2)
      (g:=fun z R => (R.1,R.2.1,(R.2.2.1,R.2.2.2,update z.1.c z.2.1.2.2 0),z.1.cost))
    · apply Build.seq (q:=Sparse.infoCode T)
        (f:=fun z : Edit n => ((z.1.1,z.1.2.1,z.1.a,z.1.b),z.2))
      unfold Portal.Header.a Portal.Header.b; scalar
    · unfold Portal.Header.c Portal.Header.cost
      apply pair (atom .snd).proj₁
      apply pair (atom .snd).proj₂.proj₁
      apply pair
      · apply pair (atom .snd).proj₂.proj₂.proj₁
        apply pair (atom .snd).proj₂.proj₂.proj₂
        apply replace <;> scalar
      · scalar
  · omega

abbrev Post (K : Type) (n d k : ℕ) := Journal K n d k × Fin n × Fin (n+n) × ℕ

def tipCode (hk : 0 < k) : Build K (tip hk) 10 :=
  (getD (atom (.inside k)) (atom (.index _))).limit (by decide)

def entryCode (hk : 0 < k) :
    Build K (fun z : Post K n d k => entry hk z.1 z.2.1 z.2.2.1 z.2.2.2) (200+writeFee d k) := by
  apply Build.limit
  · unfold entry Journal.B Journal.count Journal.s
    apply pair
    · apply Build.seq (q:=pushCode)
        (f:=fun z : Post K n d k => (z.1.1,tip hk z.1.2.2,z.2))
      exact pair (atom .fst).proj₁ (pair ((atom .fst).proj₂.proj₂.seq (tipCode hk)) (atom .snd))
    · scalar
  · omega

abbrev Roll (K : Type) (n d k l : ℕ) := Alphabet K l × Journal K n d k

def rolling (n d k τ : ℕ) := 200+flushFee n d k τ+100*(k+1)*(d+k+1)
def clearCode (H : Press K l n d k τ) : Build K (fun z : Roll K n d k l =>
    (Panel.empty k (flush H z.1 z.2.B z.2.s),z.2.s+(k+k),(0:ℕ))) (rolling n d k τ) := by
  apply Build.limit
  · apply pair
    · exact ((pair (atom .fst) (pair (atom .snd).proj₁
        (atom .snd).proj₂.proj₁)).seq (flushCode H)).seq emptyCode
    · exact pair (nadd (atom .snd).proj₂.proj₁ (natural _)) (atom .nzero)
  · unfold rolling; omega

def extra (n d k τ m : ℕ) := if m = k then rolling n d k τ else 0

def rollCode (H : Press K l n d k τ) : Meter K (fun z : Roll K n d k l => roll H z.1 z.2)
    (fun z => 100+extra n d k τ z.2.count) := by
  let p := nEq (K:=K) (atom (.snd (X:=Alphabet K l) (Y:=Journal K n d k))).proj₂.proj₂
    (natural k)
  refine ((Meter.branch p (clearCode H).meter (atom .snd).meter).equal ?_).weaken ?_
  · intro z
    by_cases f : z.2.count = k <;> simp [roll,Journal.count] at f ⊢
  · intro z; unfold extra Journal.count
    by_cases f : z.2.2.2 = k <;> simp [f]

def putCode (H : Press K l n d k τ) (hk : 0 < k) :
    Meter K (fun z : Alphabet K l × Post K n d k =>
      put H hk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun z => 500+writeFee d k+extra n d k τ (z.2.1.count+1)) := by
  apply (((pair (atom .fst) ((atom .snd).seq (entryCode hk))).meter).seq (rollCode H)).weaken
  intro z; dsimp only [entry,Journal.count]; omega

end WLMI.Panel
end

/-! # Relating the number of multiplications to the number of pivots -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
open Model Model.Build
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {X Y : Type} {A₁ A₂ A₃ h l : ℕ}
variable {τ : ℕ} {F : Frame K n (n+n)} {st : Stack n (n+n)}
  {α : Weave.Good K l} {H : Press K l n d k τ}
variable {z z' z'' : Journal K n d k} {s s' f₀ f₁ : ℕ}

structure Writes (z z' : Journal K n d k) (s f : ℕ) : Prop where
  span : Panel.span z' = Panel.span z + 2*s
  balance : z'.count+k*f = z.count+s
  placed : z'.s = z.s+2*(k*f)
  same : f = 0 → z'.B.1 = z.B.1

theorem Writes.refl (z : Journal K n d k) : Writes z z 0 0 :=
  ⟨by simp,by simp,by simp,fun _ => rfl⟩

theorem Writes.trans (g : Writes z z' s f₀) (h : Writes z' z'' s' f₁) :
    Writes z z'' (s+s') (f₀+f₁) := by
  refine ⟨by rw [h.span,g.span]; ring,?_,by rw [h.placed,g.placed]; ring,
    fun hf => (h.same (by omega)).trans (g.same (by omega))⟩
  rw [mul_add]
  have := g.balance; have := h.balance; omega

theorem Writes.single (H : Press K l n d k τ) (hk : 0 < k)
    (s : Alphabet K l) (h : ℕ) (z : Journal K n d k) (i : Fin n) (e : Fin (n+n)) :
    ∃ f, Writes z (put H hk s z i e h) 1 f ∧
      extra n d k τ (z.count+1) = f * rolling n d k τ := by
  by_cases he : z.count+1 = k
  · refine ⟨1,⟨span_put ..,?_,?_,by simp⟩,by simp [extra,he]⟩ <;>
      simp only [put,roll,entry,Journal.count,Journal.s] at he ⊢ <;> simp [he]; omega
  · refine ⟨0,⟨span_put ..,?_,?_,?_⟩,by simp [extra,he]⟩ <;>
      simp only [put,roll,entry,Journal.count,Journal.s,Journal.B] at he ⊢ <;> simp [he,Panel.push]

abbrev Walk (K : Type) (n d k : ℕ) := Portal.Header n × Journal K n d k
abbrev RunIn (K : Type) (n d k l : ℕ) :=
  Alphabet K l × Stack n (n+n) × Walk K n d k
abbrev PopIn (K : Type) (n d k l : ℕ) :=
  RunIn K n d k l × Triple n (n+n) × Stack n (n+n) × Walk K n d k

variable (H : Press K l n d k τ) (hk : 0 < k) (T : ℕ)

def payload (z : PopIn K n d k l) : Alphabet K l × Post K n d k :=
  (z.1.1,z.2.2.2.2,z.2.1.1,z.2.1.2.2,z.2.2.2.1.c z.2.1.2.2)
def changes (z : PopIn K n d k l) : Edit n :=
  (z.2.2.2.1,z.2.1,z.2.2.1.head?.map fun v => v.2.1)

def perform (z : PopIn K n d k l) : Walk K n d k :=
  (revise T (changes z).1 z.2.1 (changes z).2.2,
     put H hk z.1.1 z.2.2.2.2 z.2.1.1 z.2.1.2.2 (z.2.2.2.1.c z.2.1.2.2))

def per (n d k : ℕ) := 4000*(n+1)+pushFee d k

def popTime (n d k τ m : ℕ) := 3000*(n+1)+pushFee d k+extra n d k τ (m+1)

def corePop : Meter K (perform H hk T)
    (fun z => 2850*(n+1)+writeFee d k+extra n d k τ (z.2.2.2.2.count+1)) := by
  have u : Build K (changes (K:=K) (n:=n) (d:=d) (k:=k) (l:=l)) 100 := by
    apply Build.limit
    · unfold changes
      apply pair
      · scalar
      · apply pair
        · scalar
        · apply mapO (g:=fun _ (a : Triple n (n+n)) => a.2.1)
          · apply headCode; scalar
          · scalar
    · decide
  have v : Build K (payload (K:=K) (n:=n) (d:=d) (k:=k) (l:=l)) 200 := by
    apply Build.limit
    · unfold payload Portal.Header.c; scalar
    · decide
  apply (((u.seq (reviseCode T)).meter).pair (v.meter.seq (putCode H hk))).weaken
  intro z; dsimp only [payload]; omega

def popCode : Meter K (perform H hk T)
    (fun z => popTime n d k τ z.2.2.2.2.count) := by
  apply (corePop H hk T).weaken
  intro z
  unfold popTime pushFee writeFee
  ring_nf
  omega

/-- The actual pivot test uses the entire buffer, independently of
the interval selected by the preceding search. -/
def permitted (z : Journal K n d k) (i : Fin n) (e : Fin (n+n)) : Bool :=
  decide (z.s + (z.count+z.count) + 2 ≤ d) &&
    decide (locate z.B.1.1 e = none) && !decide (value z.B i e = 0)

def permittedCode (hk : 0 < k) :
    Build K (fun z : PopIn K n d k l => permitted z.2.2.2.2 z.2.1.1 z.2.1.2.2)
      (1000*(n+1)+1180*(k+1)*(d+k+1)) := by
  apply Build.limit
  · unfold permitted Journal.B Journal.s Journal.count
    apply bandB
    · apply bandB
      · apply natLE
        · apply nadd
          · apply nadd
            · scalar
            · apply nadd <;> scalar
          · exact natural 2
        · exact natural d
      · apply Build.empty
        apply locateCode <;> scalar
    · apply bn; apply isZero
      apply Build.seq (q:=Panel.valueCode)
        (f:=fun z : PopIn K n d k l =>
          (z.2.2.2.2.1,(⟨0,hk⟩ : Fin k),z.2.1.1,z.2.1.2.2,0))
      apply pair
      · scalar
      · apply pair (atom (.index _))
        apply pair
        · scalar
        · apply pair
          · scalar
          · exact atom .nzero
  · omega

def checked (u : PopIn K n d k l) : Walk K n d k :=
  if permitted u.2.2.2.2 u.2.1.1 u.2.1.2.2 then perform H hk T u else u.2.2.2

/-- A rejected update leaves the previous header and journal in place.
It cannot corrupt a later operation in the unwind. -/
def checkedCode : Meter K (checked H hk T)
    (fun z => 3900*(n+1)+pushFee d k+extra n d k τ (z.2.2.2.2.count+1)) := by
  apply (Meter.branch (permittedCode hk) (corePop H hk T) (atom .snd).proj₂.proj₂.meter).weaken
  intro z
  unfold pushFee writeFee
  split <;> ring_nf <;> omega

def popRun (x : RunIn K n d k l) (g : Triple n (n+n)) (s : Stack n (n+n)) (v : Walk K n d k) :=
  (checkedCode H hk T).program.run (x,g,s,v)

def undo : Cmd K (RunIn K n d k l) (Walk K n d k) :=
  .unwind (.seq (.atom .snd) (.atom .fst)) (.seq (.atom .snd) (.atom .snd))
    (checkedCode H hk T).program

end WLMI.Panel
end

/-! # Amortized time for the actual popped path -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Panel
open Function Finset Layer Delay
open WLMI.Flag (partition untag tag)
variable {K : Type} [Field K] {n d k m L T : ℕ}
  {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a b : Height n} {c : Height (n+n)}
  {i j u v : Fin n} {e f : Fin (n+n)} {t r : Fin k}
open Model Model.Build
open WLMI.Flag (Alphabet)
variable [DecidableEq K] {X Y : Type} {A₁ A₂ A₃ h l : ℕ}
variable {τ : ℕ} {F : Frame K n (n+n)} {st : Stack n (n+n)}
  {α : Weave.Good K l} {H : Press K l n d k τ}
variable {z z' z'' : Journal K n d k} {hk : 0 < k} {s s' f₀ f₁ : ℕ}

variable (H : Press K l n d k τ) (hk : 0 < k) (α : Weave.Good K l)

theorem unwind_ok (hl : 0 < L) (hv : Within z F p L T) (g : Path p q L T F st)
    (hd : span z+2*st.length ≤ d) (x₀ : RunIn K n d k l) (hx : x₀.1 = α.val) :
    let v := unwindRun (popRun H hk T x₀) st (small p F,z)
    ∃ z' f, Within z' (rewind T st F) p L T ∧ Writes z z' st.length f ∧
      v.1 = (small p (rewind T st F),z') ∧
      v.2 ≤ 1 + st.length * per n d k + f * rolling n d k τ := by
  dsimp only
  induction g generalizing z with
  | nil => exact ⟨z,0,hv,Writes.refl z,rfl,by simp [unwindRun]⟩
  | @arc S x y a b c i j e st g ha he tail ih =>
    let y₁ := st.head?.map fun t => t.2.1
    let w := put H hk α.val z i e (c e)
    let F := applyArc T (S,(x,y),a,b,c) i j e y₁
    have hw : Within w F p L T := hv.put_ok H α hk g ha hl he
      (by rw [List.length_cons] at hd; omega) y₁
    obtain ⟨f,hf,ef⟩ := Writes.single H hk α.val (c e) z i e
    have dh : span w + 2*st.length ≤ d := by
      rw [List.length_cons] at hd
      have e : span w = span z + 2 * 1 := hf.span; omega
    obtain ⟨z',f',hw',hf',ev,et⟩ := ih hw dh
    have hp := (checkedCode H hk T).spec (x₀,(i,j,e),st,small p (S,(x,y),a,b,c),z)
    have eg : (popRun H hk T x₀ (i,j,e) st (small p (S,(x,y),a,b,c),z)).1 =
        (small p F,w) := by
      refine hp.1.trans ?_
      have hs : permitted z i e = true := by
        have hroom : z.s + (z.count+z.count) + 2 ≤ d := by
          rw [List.length_cons] at hd
          unfold span at hd; omega
        have hoff : locate z.B.1.1 e = none := by
          cases hj : locate z.B.1.1 e with
          | none => rfl
          | some u => exact ((hv.ready.off (Layer.locate_mem hj)).not_ge he).elim
        have hnz : value z.B i e ≠ 0 := by rw [hv.ready.exact]; exact ha.left.1
        simp [permitted,hroom,hoff,hnz]
      simp only [checked,hs,ite_true,perform,changes,hx,revise_ok]
      rfl
    rw [List.length_cons,rewind,unwindRun,eg]
    refine ⟨z',f+f',hw',by rw [add_comm st.length 1]; exact hf.trans hf',ev,?_⟩
    have hpt : (popRun H hk T x₀ (i,j,e) st (small p (S,(x,y),a,b,c),z)).2 ≤
        3900*(n+1)+pushFee d k+extra n d k τ (z.count+1) := hp.2
    rw [ef] at hpt
    dsimp only [addCost]
    rw [add_mul,one_mul,add_mul]
    have hd' : 3900*(n+1)+pushFee d k+3 ≤ per n d k := by unfold per; omega
    change (popRun H hk T x₀ (i,j,e) st (small p (S,(x,y),a,b,c),z)).2 + 3 +
      (unwindRun (popRun H hk T x₀) st (small p F,w)).2 ≤ _
    change (unwindRun (popRun H hk T x₀) st (small p F,w)).2 ≤ _ at et
    omega

theorem undo_ok (hl : 0 < L) (hv : Within z F p L T) (g : Path p q L T F st)
    (hd : span z+2*st.length ≤ d) :
    let v := (undo H hk T).run (α.val,st,small p F,z)
    ∃ z' f, Within z' (rewind T st F) p L T ∧ Writes z z' st.length f ∧
      v.1 = (small p (rewind T st F),z') ∧
      v.2 ≤ 12 + st.length * per n d k + f * rolling n d k τ := by
  obtain ⟨z',f,hw,hf,eq,et⟩ := unwind_ok H hk α hl hv g hd (α.val,st,small p F,z) rfl
  simp only [undo,Cmd.run,Atom.ticks,addCost]
  refine ⟨z',f,hw,hf,eq,?_⟩
  refine (Nat.add_le_add_left et 5).trans ?_
  omega

end WLMI.Panel
end
