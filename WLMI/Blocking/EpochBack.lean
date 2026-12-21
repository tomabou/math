import WLMI.Blocking.BandsLine

/-! # The per-search state and the cost of preparing the priority pipeline -/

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

structure Engine (J : Bands.Rack K n h) (d k l b₀ j₀ M χ τ : ℕ) where
  hn : 0 < n
  hh : n+n ≤ 2^h
  hk : 0 < k
  kh : k ≤ 2^h
  hit : k < M*2^j₀
  line : Line K (Bands.Deck J d k l) (Node n) 500 j₀
  law : Bands.Works J 0 b₀ M χ (Flow.limit (Chase.size n) j₀) line
  press : Press K l n d k τ

abbrev Facts (K : Type) (n l : ℕ) :=
  Alphabet K l × Wt (n+n) × Height (n+n) × Perm (n+n) × Bits (n+n) l
abbrev State (J : Bands.Rack K n h) (d k l : ℕ) :=
  Walk K n d k × ℕ × Ribbon.Index J.tree (d+k) l
abbrev Raw (J : Bands.Rack K n h) (d k l : ℕ) := Facts K n l × State J d k l

def stored (J : Bands.Rack K n h) (L : ℕ) (o : Perm (n+n)) (w : Bits (n+n) l)
    (v : Walk K n d k) (d₀ : ℕ) : State J d k l :=
  (v,d₀,Ribbon.load J.tree w o (Bands.data k L v.2.B.1 v.1.c))

def raw (J : Bands.Rack K n h) (α : Alphabet K l) (p q : Wt (n+n)) (L : ℕ)
    (c₀ : Height (n+n)) (o : Perm (n+n)) (w : Bits (n+n) l)
    (F : Frame K n (n+n)) (z : Journal K n d k) (d₀ : ℕ) : Raw J d k l :=
  ((α,q,c₀,o,w),stored J L o w (small p F,z) d₀)

variable (E : Engine J d k l b₀ j₀ M χ τ)
def prepare (J : Bands.Rack K n h) (hk : 0 < k) (L : ℕ) (v : Raw J d k l) :
    Bands.Deck J d k l × ℕ :=
  let B := v.2.1.2.B
  let H := toBoard L (v.2.1.1,v.1.2.1)
  let g := Bands.layout K hk (B.2.height,v.1.2.2.1)
  ((v.1.1,(H,B,g),v.1.2.2.2.1,v.2.2.2,Bands.lamps J ∅),v.2.2.1)

def frontFee (n k h : ℕ) := 12000*(n+k+1)*(h+1)

def prepareCode (L : ℕ) :
    Build K (prepare (l:=l) (d:=d) J E.hk L) (frontFee n k h) := by
  apply Build.limit
  · unfold prepare
    apply pair
    · apply pair
      · scalar
      · apply pair
        · apply pair
          · exact (pair (atom .snd).proj₁.proj₁ (atom .fst).proj₂.proj₁).seq (toBoardCode L E.hn E.hh)
          · apply pair
            · exact (atom .snd).proj₁.proj₂.proj₁
            · exact (pair (atom .snd).proj₁.proj₂.proj₁.proj₂.proj₂.proj₁
                (atom .fst).proj₂.proj₂.proj₁).seq (Bands.layoutCode E.hk E.kh)
        · exact pair (atom .fst).proj₂.proj₂.proj₂.proj₁ (pair (atom .snd).proj₂.proj₂ (Bands.light (hn:=E.hn) J))
    · scalar
  · unfold frontFee; ring_nf; omega

theorem prepare_eq (hk : 0 < k) :
    prepare J hk L (raw J α.val p q L c₀ o w (S,(x,y),a,b,c) z d₀) =
      (Bands.input J S x y p q L a b c z.B c₀ (Bands.permute K hk z.B.2.height) o α.val w,d₀) := by
  change ((α.val,(toBoard L (header S x y a b c p,q),z.B,
      Bands.layout K hk (z.B.2.height,c₀)),o,
      Ribbon.load J.tree w o (Bands.data k L z.B.1 c),Bands.lamps J ∅),d₀) = _
  rw [prepared]
  simp only [Bands.input,Bands.seed,Bands.deck,Bands.image,Bands.active_empty]
  rfl

def seek (L : ℕ) : Cmd K (Raw J d k l) (Answer n) :=
  .seq (prepareCode E L).program ((Bands.handler J E.hn E.hh E.line).code L).program

def risk (n j : ℕ) := Top.risk (Chase.size n) (n+n) j

def price (d k h l M χ j : ℕ) := Top.unit (Bands.pay d k h l M χ) j
def perToken (d k h l M χ j : ℕ) := 2*price d k h l M χ j+6000*(h+1)
def perSearch (n d k h l b₀ j M χ : ℕ) :=
  50000*(n+k+1)*(h+1)+Top.expense (Chase.size n) 500 j+price d k h l M χ j*(b₀*2^j)

theorem seek_ok
    (hv : Within z (S,(x,y),a,b,c) p L T) (hc : Survive L c₀ c)
    (ho : Ranked o p c₀ (fun _ => True))
    (hr : Running D (partition K n) p q L T (work S x y ((a,b,c),d₀,none))) (α : Weave.Good K l) :
    ∃ t v, Trip S x y p q L T ((a,b,c),d₀,none) t v ∧
      Likely (fun w => let out := (seek E L).run (raw J α.val p q L c₀ o w (S,(x,y),a,b,c) z d₀)
        out.1 = v ∧ out.2 + 5000*(n+1) ≤ perSearch n d k h l b₀ j₀ M χ + t*perToken d k h l M χ j₀)
        (risk n j₀) := by
  obtain ⟨G,g⟩ := graph S x y p q L b c
  have s := Bands.scene hv.part hr.valid hr.good hv.ready hc g (Bands.sorted_ok K E.hk _) ho
  obtain ⟨t,v,ht,hw⟩ := Bands.Works.search J (@E.law) E.hn E.hh E.hit s hr hv.part α
  refine ⟨t,v,ht,hw.map ?_⟩
  intro w h₁
  obtain ⟨he,hp⟩ := (prepareCode E L).spec (raw J α.val p q L c₀ o w (S,(x,y),a,b,c) z d₀)
  rw [prepare_eq] at he
  simp only [seek,Cmd.run,addCost,he]
  refine ⟨h₁.1,le_trans (Nat.add_le_add_right (Nat.add_le_add hp h₁.2) _) ?_⟩
  unfold perSearch perToken price Chase.charge frontFee
  ring_nf; omega

end WLMI.Epoch
end

/-! # The columns removed between consecutive searches -/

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

abbrev Change (n : ℕ) := Height (n+n) × Height (n+n)

def lost (L : ℕ) (c : Change n) (e : Fin (n+n)) :=
  decide (L ≤ c.1 e) && !(decide (L ≤ c.2 e))
def gone (L : ℕ) (c c' : Height (n+n)) := (List.finRange (n+n)).filter (lost L (c,c'))

theorem mem_gone {e : Fin (n+n)} :
    e ∈ gone L c c' ↔ L ≤ c e ∧ ¬ L ≤ c' e := by simp [gone,lost]

theorem gone_length (h : Survive L c c') :
    (gone L c c').length + alive L c' = alive L c := by
  have hf : (gone L c c').toFinset =
      (univ.filter fun e => L ≤ c e) \ (univ.filter fun e => L ≤ c' e) := by
    ext; simp only [List.mem_toFinset,mem_gone,mem_sdiff,mem_filter,mem_univ,true_and]
  have hn : (gone L c c').Nodup := (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hn,hf]
  apply card_sdiff_add_card_eq_card
  intro i hi
  obtain ⟨hu,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hu,by rw [← h _ he]; exact he⟩

def goneCode (L : ℕ) : Build K (fun z : Change n => gone L z.1 z.2)
    (500*(n+1)) := by
  apply Build.limit
  · refine (Chase.collect (X:=Change n) (m:=n+n) (P:=lost L) (b:=100)
        (g:=fun _ => id) (f:=fun _ => id) (atom .snd) ?_ (atom .snd)).equal ?_
    · apply Build.limit
      · unfold lost; chrom <;> exact natural L
      · decide
    · intro z; simp only [List.map_id,gone]
  · norm_num; ring_nf; omega

variable (J : Bands.Rack K n h)
abbrev Book (d k l : ℕ) := Perm (n+n) × Ribbon.Index J.tree (d+k) l
def discard (e : Fin (n+n)) (v : Book J d k l) : Book J d k l :=
  (v.1,Ribbon.erase J.tree v.1 v.2 e)
def shrink (g : List (Fin (n+n))) (v : Book J d k l) : Book J d k l :=
  g.foldl (fun u e => discard J e u) v

def without (A : Tab K (d+k) (n+n)) (g : List (Fin (n+n))) :
    Tab K (d+k) (n+n) := fun j e => if e ∈ g then 0 else A j e

theorem shrink_ok (ho : Ordering.Correct o) (w : Bits (n+n) l)
    (g : List (Fin (n+n))) (A : Tab K (d+k) (n+n)) :
    shrink J g (o,Ribbon.load J.tree w o A) =
      (o,Ribbon.load J.tree w o (without A g)) := by
  induction g generalizing A with
  | nil => rw [show without A [] = A by funext j e; simp [without]]; rfl
  | cons e g ih =>
    have h : without (Ribbon.cut A e) g = without A (e::g) := by
      funext j f
      by_cases hf : f = e <;> simp [without,Ribbon.cut,hf]
    change shrink J g (o,Ribbon.erase J.tree o (Ribbon.load J.tree w o A) e) = _
    rw [Ribbon.erase_ok _ _ ho,ih,h]

theorem without_gone (hs : Survive L c c') (B : Base K n d) :
    without (Bands.data k L B c) (gone L c c') = Bands.data k L B c' := by
  funext j e
  by_cases he : L ≤ c' e
  · have h : L ≤ c e := by rw [← hs _ he]; exact he
    simp [without,mem_gone,Bands.data,he,h]
  · by_cases h : L ≤ c e <;> simp [without,mem_gone,Bands.data,he,h]

def removal (d k h l : ℕ) := 105+Ribbon.eraseFee (d+k) h l

def shrinkCode : Meter K (fun z : List (Fin (n+n)) × Book J d k l => shrink J z.1 z.2)
    (fun z => 6+z.1.length*removal d k h l) := by
  refine (Meter.unwind (K:=K) (f:=shrink J) (h:=fun i _ => discard J i) (a:=100+Ribbon.eraseFee (d+k) h l)
    (fun _ => rfl) (fun _ _ _ => rfl) ?_).weaken ?_
  · apply Build.limit
    · unfold discard
      exact pair (atom .snd).proj₂.proj₁
        ((pair (atom .snd).proj₂.proj₁ (pair (atom .snd).proj₂.proj₂ (atom .fst))).seq
          (Ribbon.eraseCode J.tree))
    · omega
  · intro u; unfold removal; ring_nf; omega

end WLMI.Epoch
end

/-! # Rebuild only when a full journal has been merged -/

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

def dataCode (k L : ℕ) : Build K (fun z : Base K n d × Height (n+n) =>
    Bands.data k L z.1 z.2) (1000*(n+1)*(d+k+1)) := by
  let row := fun (z : Base K n d × Height (n+n)) (e : Fin (n+n)) =>
    if L ≤ z.2 e then Bands.target k z.1 e else 0
  let t : Build K (fun z : (Base K n d × Height (n+n)) × Fin (n+n) =>
      row z.1 z.2) (300*(d+k+1)) := by
    apply Build.limit
    · unfold row
      apply Build.cond
      · apply natLE (natural L); scalar
      · exact (pair (atom .fst).proj₁ (atom .snd)).seq Bands.targetCode
      · exact Half.zeros
    · omega
  apply Build.limit
  · apply ((table (f:=row) t).seq transCode).equal
    intro z; funext j e
    simp only [Panel.trans,row,Bands.data]
    split <;> rfl
  · ring_nf; omega

variable (J : Bands.Rack K n h)
def reload (n d k h l : ℕ) :=
  2000*(n+1)*(d+k+1)+Ribbon.loadFee (n+n) (d+k) h l

abbrev SetIn (_J : Bands.Rack K n h) (d k l : ℕ) :=
  Bits (n+n) l × Perm (n+n) × Walk K n d k
def freshCode (L : ℕ) : Build K (fun v : SetIn J d k l =>
    Ribbon.load J.tree v.1 v.2.1 (Bands.data k L v.2.2.2.B.1 v.2.2.1.c))
    (reload n d k h l) := by
  apply Build.limit
  · exact (pair (atom .fst) (pair (atom .snd).proj₁
      ((pair (atom .snd).proj₂.proj₂.proj₁.proj₁
        (atom .snd).proj₂.proj₁.proj₂.proj₂.proj₁.proj₂.proj₂).seq
        (dataCode k L)))).seq (Ribbon.loadCode J.tree)
  · unfold reload; ring_nf; omega

abbrev Update (d k l : ℕ) := Raw J d k l × Walk K n d k

def reuse (L : ℕ) (u : Update J d k l) :=
  (shrink J (gone L u.1.2.1.1.c u.2.1.c) (u.1.1.2.2.2.1,u.1.2.2.2)).2

def renew (L : ℕ) (u : Update J d k l) :=
  if u.2.2.s ≤ u.1.2.1.2.s then reuse J L u else
    Ribbon.load J.tree u.1.1.2.2.2.2 u.1.1.2.2.2.1 (Bands.data k L u.2.2.B.1 u.2.1.c)

def renewal (L : ℕ) (u : Update J d k l) :=
  1000*(n+1) + (if u.2.2.s ≤ u.1.2.1.2.s then
    (gone L u.1.2.1.1.c u.2.1.c).length*removal d k h l else reload n d k h l)

def reuseCode (L : ℕ) : Meter K (reuse J L (d:=d) (k:=k) (l:=l))
    (fun u => 800*(n+1)+(gone L u.1.2.1.1.c u.2.1.c).length * removal d k h l) := by
  let pre : Build K (fun u : Update J d k l =>
      (gone L u.1.2.1.1.c u.2.1.c,((u.1.1.2.2.2.1,u.1.2.2.2) : Book J d k l)))
      (700*(n+1)) := by
    apply Build.limit
    · apply pair
      · apply Build.seq (q:=goneCode L)
          (f:=fun u : Update J d k l => (u.1.2.1.1.c,u.2.1.c))
        unfold Portal.Header.c; scalar
      · scalar
    · omega
  exact ((pre.meter.seq (shrinkCode J)).seq (atom .snd).meter).weaken (fun _ => by dsimp only; omega)

def renewCode (L : ℕ) : Meter K (renew J L (d:=d) (k:=k) (l:=l)) (renewal J L) := by
  let c₁ : Build K (fun u : Update J d k l => decide (u.2.2.s ≤ u.1.2.1.2.s)) 100 := by
    apply Build.limit; unfold Journal.s; chrom; decide
  let c₂ : Build K (fun u : Update J d k l =>
      (u.1.1.2.2.2.2,u.1.1.2.2.2.1,u.2)) 100 := by
    apply Build.limit; scalar; decide
  apply ((Meter.branch c₁ (reuseCode J L) (c₂.seq (freshCode J L)).meter).equal
    (h:=renew J L) (by intro u; simp [renew])).weaken
  intro u; simp only [renewal,decide_eq_true_eq]; split <;> omega

theorem renew_ok (hk : 0 < k) (ho : Ordering.Correct o)
    (α : Alphabet K l) (w : Bits (n+n) l) (F' : Frame K n (n+n))
    (hw : Writes z z' t₀ f₀) (hs : Survive L F.2.2.2.2 F'.2.2.2.2) :
    let v := (raw J α p q L c₀ o w F z d₀,(small p F',z'))
    renew J L v = Ribbon.load J.tree w o (Bands.data k L z'.B.1 F'.2.2.2.2) ∧
    renewal J L v ≤ 1000*(n+1) +
      (gone L F.2.2.2.2 F'.2.2.2.2).length*removal d k h l + f₀*reload n d k h l := by
  dsimp only [renew,renewal,raw,stored,reuse,small,Portal.head,Portal.Header.c]
  split
  · next he =>
    have hh := hw.placed
    have h₀ : f₀ = 0 := by
      by_contra! hn
      have hp := Nat.mul_pos hk (Nat.pos_of_ne_zero hn)
      omega
    rw [shrink_ok J ho,without_gone hs,hw.same h₀]
    exact ⟨rfl,by omega⟩
  · next he =>
    have hf : 1 ≤ f₀ := by
      have := hw.placed
      by_contra! hl
      rw [show f₀ = 0 by omega] at this
      simp at this; omega
    have hh := Nat.mul_le_mul_right (reload n d k h l) hf
    exact ⟨rfl,by omega⟩

end WLMI.Epoch
end

/-! # Compiling the transition from one frozen search to the next -/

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

abbrev Reply (J : Bands.Rack K n h) (d k l : ℕ) := Raw J d k l × Answer n
abbrev Result (J : Bands.Rack K n h) (d k l : ℕ) := State J d k l ⊕ Walk K n d k

def route (J : Bands.Rack K n h) (an : Answer n) (v : Walk K n d k)
    (b : Ribbon.Index J.tree (d+k) l) : Result J d k l :=
  match an.2.2.head? with
  | none => .inr v
  | Option.some _ => .inl (v,an.2.1,b)

def routeCode : Build K (fun u : Answer n × Walk K n d k × Ribbon.Index J.tree (d+k) l =>
    route J u.1 u.2.1 u.2.2) 100 := by
  apply Build.limit
  · apply (casesO (K:=K) (p:=fun u : Answer n × Walk K n d k × Ribbon.Index J.tree (d+k) l => u.1.2.2.head?)
      (f:=fun u => Sum.inr u.2.1) (g:=fun u _ => Sum.inl (u.2.1,u.1.2.1,u.2.2))
      (headCode (atom .fst).proj₂.proj₂)
      (Build.right (atom .snd).proj₁)
      (Build.left (pair (atom .fst).proj₂.proj₁
        (pair (atom .fst).proj₁.proj₂.proj₁ (atom .fst).proj₂.proj₂)))).equal
    intro u; unfold route; cases u.1.2.2.head? <;> rfl
  · decide

def parameters (u : Reply J d k l) : RunIn K n d k l :=
  let v := u.1.2.1
  (u.1.1.1,u.2.2.2,(v.1.1,v.1.2.1,u.2.1,v.1.cost),v.2)

def parametersCode : Build K (parameters (J:=J) (d:=d) (k:=k) (l:=l)) 200 := by
  apply Build.limit; unfold parameters; dsimp only [Portal.Header.cost]; scalar; decide

variable (E : Engine J d k l b₀ j₀ M χ τ)
def rebuild (T : ℕ) (u : Reply J d k l) := (undo E.press E.hk T).run (parameters u)
def follow (L T : ℕ) (u : Reply J d k l) : Result J d k l :=
  let v := (rebuild E T u).1
  route J u.2 v (renew J L (u.1,v))
def followFee (L T : ℕ) (u : Reply J d k l) :=
  500+(rebuild E T u).2+renewal J L (u.1,(rebuild E T u).1)

def continueCode (L : ℕ) : Meter K (fun u : Reply J d k l × Walk K n d k =>
    route J u.1.2 u.2 (renew J L (u.1.1,u.2)))
    (fun u => 200+renewal J L (u.1.1,u.2)) := by
  apply ((pair (atom .fst).proj₂ (atom .snd) |>.meter).pair
    (((pair (atom .fst).proj₁ (atom .snd)).meter).seq (renewCode J L)) |>.seq
      (show Meter K (fun u : (Answer n × Walk K n d k) × Ribbon.Index J.tree (d+k) l =>
        route J u.1.1 u.1.2 u.2) (fun _ => 140) from
        (((pair (atom .fst).proj₁ (pair (atom .fst).proj₂ (atom .snd))).seq routeCode).limit
          (by decide)).meter)).weaken
  intro u; omega

def followCode (L T : ℕ) : Meter K (follow E L T) (followFee E L T) := by
  apply (((atom .copy).meter.pair (parametersCode.meter.seq (exactMeter (undo E.press E.hk T)))).seq
    (continueCode L)).weaken
  intro u; dsimp only [followFee,rebuild]; omega

def step (L T : ℕ) : Cmd K (Raw J d k l) (Result J d k l) :=
  .seq (.pair (.atom .copy) (seek E L)) (followCode E L T).program

theorem step_le {u : Raw J d k l} {an : Answer n} (hv : ((seek E L).run u).1 = an) :
    ((step E L T).run u).1 = follow E L T (u,an) ∧
      ((step E L T).run u).2 ≤ 3+((seek E L).run u).2+followFee E L T (u,an) := by
  simp only [step,Cmd.run,Atom.ticks,hv,addCost]
  have h := (followCode E L T).spec (u,an)
  exact ⟨h.1,by have := h.2; omega⟩

end WLMI.Epoch
end

/-! # Cost of replay on a correct search, including index maintenance -/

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

variable {an : Answer n} {F' : Frame K n (n+n)}

def dispatch (J : Bands.Rack K n h) (L : ℕ) (p : Wt (n+n)) (o : Perm (n+n))
    (w : Bits (n+n) l) (an : Answer n) (F' : Frame K n (n+n)) (z' : Journal K n d k) :
    Result J d k l :=
  if an.2.2 = [] then .inr (small p F',z') else
    .inl (stored J L o w (small p F',z') an.2.1)

def paid (n d k h l τ : ℕ) := rolling n d k τ + reload n d k h l

def back (n d k h l τ L : ℕ) (c c' : Height (n+n)) (t f : ℕ) :=
  (gone L c c').length * removal d k h l + t * per n d k + f * paid n d k h l τ

theorem back_ok (ho : Ordering.Correct o)
    (hh₀ : Survive L F.2.2.2.2 F'.2.2.2.2) (hw : Writes z z' an.2.2.length f₀)
    (α : Alphabet K l) (w : Bits (n+n) l)
    (he : (rebuild E T (raw J α p q L c₀ o w F z d₀,an)).1 = (small p F',z'))
    (ht : (rebuild E T (raw J α p q L c₀ o w F z d₀,an)).2 ≤
      12 + an.2.2.length * per n d k + f₀ * rolling n d k τ) :
    let u := (raw J α p q L c₀ o w F z d₀,an)
    follow E L T u = dispatch J L p o w an F' z' ∧
    followFee E L T u ≤ 2000*(n+1) +
      back n d k h l τ L F.2.2.2.2 F'.2.2.2.2 an.2.2.length f₀ := by
  obtain ⟨hs,hu⟩ := renew_ok J (p:=p) (q:=q) (c₀:=c₀) (d₀:=d₀) E.hk ho α w F' hw hh₀
  simp only [follow,followFee,he,hs]
  constructor
  · unfold route dispatch
    cases an.2.2 <;> simp [stored,small,Portal.head,Portal.Header.c]
  · unfold back paid
    rw [mul_add f₀]
    omega

theorem positive {m : Move n} (he : Trip S x y p q L T m t₀ an) : 0 < t₀ := by
  cases he <;> omega

def allPivots (L T : ℕ) (p q : Wt (n+n)) (u : ℕ) (F : Frame K n (n+n)) (d₀ : ℕ) :=
  pivots L T p q u (F,d₀,none)

theorem step_ok (hl : 0 < L)
    (hv : Within z (S,(x,y),a,b,c) p L T) (hc : Survive L c₀ c)
    (ho : Ranked o p c₀ (fun _ => True))
    (hr : Running D (partition K n) p q L T (work S x y ((a,b,c),d₀,none)))
    (hu : remaining L (work S x y ((a,b,c),d₀,none)) < u₀)
    (hd : span z+2*allPivots L T p q u₀ (S,(x,y),a,b,c) d₀ ≤ d) (α : Weave.Good K l) :
    ∃ t an z' f, let F' := (post S x y T an).1
      0 < t ∧ Outcome D S x y p q L T ((a,b,c),d₀,none) u₀ t an ∧
      Within z' F' p L T ∧ Writes z z' an.2.2.length f ∧ Survive L c F'.2.2.2.2 ∧
      Likely (fun w => let out := (step E L T).run (raw J α.val p q L c₀ o w (S,(x,y),a,b,c) z d₀)
        out.1 = dispatch J L p o w an F' z' ∧ out.2+20 ≤
          perSearch n d k h l b₀ j₀ M χ + t * perToken d k h l M χ j₀ +
          back n d k h l τ L c F'.2.2.2.2 an.2.2.length f) (risk n j₀) := by
  obtain ⟨t,an,he,gl⟩ := seek_ok E hv hc ho hr α
  have g := outcome hr he hu
  have h₁ : Within z (startFrame S x y an) p L T :=
    ⟨hv.len,hv.part,hv.room,hv.ready.lower g.rows g.labels⟩
  have hp : span z+2*an.2.2.length ≤ d := by
    change span z+2*pivots L T p q u₀ (work S x y ((a,b,c),d₀,none)) ≤ d at hd
    by_cases hn : an.2.2 = []
    · rw [hn,List.length_nil]; omega
    · rw [(g.go hn).2.2.2.1] at hd; omega
  obtain ⟨z',f,hz,hf,eq,tm⟩ := undo_ok E.press E.hk α hl h₁ g.path hp
  have hs : Survive L c (post S x y T an).1.2.2.2.2 := g.labels.trans (g.path.live hl)
  refine ⟨t,an,z',f,positive he,g,hz,hf,hs,gl.map ?_⟩
  intro w hw
  obtain ⟨h₂,h₃⟩ := step_le E (T:=T) hw.1
  obtain ⟨h₄,h₅⟩ := back_ok E (T:=T) (d₀:=d₀) (F:=(S,(x,y),a,b,c)) (p:=p) (q:=q) (c₀:=c₀)
    (an:=an) ho.ok hs hf α.val w eq tm
  refine ⟨h₂.trans h₄,?_⟩
  have hh := hw.2
  dsimp only at *
  omega

end WLMI.Epoch
end
