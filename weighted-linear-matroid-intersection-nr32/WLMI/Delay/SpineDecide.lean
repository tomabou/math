import WLMI.Delay.SpineKeep

/-! # A deletion-only tournament for the free rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss WLMI.Flag Skin
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}

def active (L : ℕ) (a₀ : Lab n (n+n)) (U : Height n) (i : Fin n) :=
  a₀ i = none ∧ L ≤ U i

def Free (R : Perm n) (L : ℕ) (z : Thin K n (n+n)) :=
  Ranked R 0 z.U (active L z.names.1 z.U)

theorem Free.next (hr : Free R L z) (i j : Fin n) (e : Fin (n+n)) (v : Option (Fin n)) :
    Free R L (pushArc T z i j e v) := by
  apply Ranked.restrict hr
  intro k hk
  change update z.names.1 i (Option.some e) k = none ∧ L ≤ update z.U i T k at hk
  have he : k ≠ i := by rintro rfl; simp at hk
  rw [update_of_ne he,update_of_ne he] at hk
  exact ⟨hk,rfl,update_of_ne he ..⟩

theorem Free.rewind (hr : Free R L z) (s : Stack n (n+n)) : Free R L (Sparse.undo T s z) := by
  induction s generalizing z with
  | nil => exact hr
  | cons g s ih => exact ih (hr.next _ _ _ _)

theorem Free.carry (hr : Free R L z) {g : Ticket n (n+n)} (hg : Sparse.Fits L z.U d g) :
    Free R L (current (Sparse.carry T z d g)) := by
  rcases g with ((_ | u) | (u | (v | s)))
  · exact hr
  · exact hr
  · apply Ranked.restrict hr
    intro i hi
    have hd : d < L := hg.1
    change z.names.1 i = none ∧ L ≤ update z.U u.1 d i at hi
    have he : i ≠ u.1 := by rintro rfl; simp at hi; omega
    rw [update_of_ne he] at hi
    exact ⟨hi,rfl,update_of_ne he ..⟩
  · exact hr
  · exact hr.rewind _

def entries (R : Perm n) (L : ℕ) (a₀ : Lab n (n+n)) (U : Height n) (i : Fin n) :
    Cand (Fin n) :=
  if a₀ i = none then if L ≤ U i then Option.some (price (R.2 i).val,i) else none else none

theorem entries_ok {v : Key × Fin n} :
    entries R L a₀ U i = Option.some v ↔
      active L a₀ U i ∧ (price (R.2 i).val,i) = v := by
  unfold entries active
  split_ifs <;> simp_all

theorem entries_update (R : Perm n) (L : ℕ) (a₀ : Lab n (n+n)) (U : Height n)
    (i : Fin n) (b : Option (Fin (n+n))) (d : ℕ) (he : b ≠ none ∨ d < L) :
    entries R L (update a₀ i b) (update U i d) = update (entries R L a₀ U) i none := by
  funext j
  by_cases hh : j = i
  · rcases he with h|h
    · simp [hh,entries,h]
    · simp [hh,entries,h.not_ge]
  · simp [hh,entries]

abbrev Race (K : Type) [Field K] [DecidableEq K] (n h : ℕ) :=
  Fast.TreeCost K (Fin n) n (200*(h+1)*n) (200*(h+1))

def first (H : Race K n h) (x : H.Data) := (H.win x).map Prod.snd

theorem first_ok (H : Race K n h) (hr : Free R L z) :
    first H (H.load (entries R L z.names.1 z.U)) = Layer.root L z.pair z.U := by
  let v := entries R L z.names.1 z.U
  unfold first Layer.root
  cases hw : H.win (H.load (entries R L z.names.1 z.U)) with
  | none =>
    cases hx : Layer.first z.U (fun i => z.pair.1.2 i = none ∧ L ≤ z.U i) with
    | none => rfl
    | some i =>
      have hi : v i = Option.some (price (R.2 i).val,i) :=
        entries_ok.mpr ⟨(first_some hx).1,rfl⟩
      obtain ⟨_,h,_⟩ := H.lower hi
      exact False.elim (by rw [hw] at h; contradiction)
  | some u =>
    obtain ⟨i,hi⟩ := H.member hw
    obtain ⟨ha,rfl⟩ := entries_ok.mp hi
    apply Eq.symm
    apply first_eq ha
    intro j hj
    have ht : v j = Option.some (price (R.2 j).val,j) := entries_ok.mpr ⟨hj,rfl⟩
    obtain ⟨y,hy,he⟩ := H.lower ht
    rw [hw] at hy
    cases hy
    have hp : ((R.2 i).val:ℝ) ≤ (R.2 j).val := real_mono he
    have hv : R.2 i ≤ R.2 j := by exact_mod_cast hp
    have hc := rank_le.mp (Ranked.sorted hr i j ha hj hv)
    exact (hc.resolve_left (lt_irrefl _)).2

theorem enumeration (n : ℕ) (t : ℝ) (i : Fin n) :
    produce (fun v : ℝ => (v,v+1)) n t i = t+i.val := by
  induction n generalizing t with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [produce]
    | succ j => simp [produce,ih]; ring

def enumerateCode {X : Type} (n : ℕ) :
    Build K (fun _ : X => fun i : Fin n => (i.val : ℝ)) (10+n*20) := by
  apply Build.limit
  · apply (emit (g:=fun (_ : X) (v : ℝ) => (v,v+1)) n (atom .zero)
      (Build.pair (atom .snd) (radd (atom .snd) (atom .one)))).equal
    intro x; funext i; simp [enumeration]
  · omega

def entriesCode (L : ℕ) : Build K (fun x : Perm n × Lab n (n+n) × Height n =>
    entries x.1 L x.2.1 x.2.2) (50+n*200) := by
  apply Build.limit
  · apply share (f := fun _ : Perm n × Lab n (n+n) × Height n =>
      fun i : Fin n => (i.val:ℝ)) (g := fun x r i =>
      if x.2.1 i = none then if L ≤ x.2.2 i then Option.some (price (r (x.1.2 i)),i)
      else none else none)
    · exact enumerateCode n
    · apply table
      apply Build.cond
      · chrom
      · apply Build.cond
        · apply natLE
          · exact natural L
          · chrom
        · apply Build.some; apply Build.pair
          · scalar
          · scalar
        · exact atom .nil
      · exact atom .nil
  · norm_num; omega

end WLMI.Spine
end

/-! # The stored data of a blocking search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss WLMI.Flag Skin
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}

structure Kit (K : Type) [Field K] [DecidableEq K] (n h : ℕ) where
  pos : 0 < n
  tall : n+n ≤ 2^h
  row : Buffer.Store K ℕ n (100*(h+1)*n) (100*(h+1))
  col : Buffer.Store K ℕ (n+n) (100*(h+1)*(n+n)) (100*(h+1))
  race : Race K n h
  forest : Ribbon.Forest K (n+n) h

def kit (hn : 0 < n) (hh : n+n ≤ 2^h) : Kit K n h := by
  have ha : n ≤ 2^h := by omega
  exact ⟨hn,hh,Buffer.balanced _ hn ha,Buffer.balanced _ (by omega) hh,Fast.selector _ hn ha,
    SumTree.balanced _ (by omega) hh⟩

abbrev width (n r : ℕ) := span r+outer n
def masked (L : ℕ) (c : Height (n+n)) (v : Delay.Vec K (n+n)) (e : Fin (n+n)) :=
  if L ≤ c e then v e else 0

def grid (L : ℕ) (c : Height (n+n)) (F : Pairing K n r) (v : Depot K n) :
    Tab K (width n r) (n+n) := fun j => masked L c (full F v.1 j)

theorem present (hz : Kept L T p o F z) (i : Fin n) (e : Fin (n+n)) :
    Ribbon.value (grid L z.C F z.A) (row F z.A.1 i) e ≠ 0 ↔
      z.pair.1.1 i e ≠ 0 ∧ okA L z.C e := by
  by_cases he : L ≤ z.C e
  · have hh := (hz.narrow _ he _ hz.base).recover (z:=z.A.1) i
    simp only [Ribbon.value,grid,masked,he,ite_true,okA,and_true]
    exact not_congr (congrArg (· = 0) hh).to_iff
  · simp [Ribbon.value,grid,masked,he,okA]

theorem drop (hd : d < L) (c : Height (n+n)) (F : Pairing K n r) (v : Depot K n)
    (e : Fin (n+n)) :
    Ribbon.cut (grid L c F v) e = grid L (update c e d) F v := by
  funext j f
  by_cases hh : f = e <;> simp [Ribbon.cut,grid,masked,hh,hd.not_ge]

def slot (r : ℕ) (v : Depot K n) : Fin (width n r) := Fin.natAdd (span r) v.2.1

theorem localized {v : Depot K n} (hv : ¬ last v.2.1 = true) (L : ℕ) (c : Height (n+n))
    (F : Pairing K n r) (i : Fin n) (e : Fin (n+n)) :
    update (grid L c F v) (slot r v) (masked L c (v.1.A i)) =
      grid L c F (Delay.next v i e) := by
  funext j
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m:=span r) (n:=outer n)).surjective j
  cases u with
  | inl j =>
    rw [finSumFinEquiv_apply_left]
    have hh : Fin.castAdd (outer n) j ≠ slot r v := by
      intro he; have he' := congrArg Fin.val he
      simp only [slot,Fin.val_castAdd,Fin.val_natAdd] at he'
      omega
    rw [update_of_ne hh]
    unfold grid full
    erw [Half.joinL,Half.joinL]
  | inr j =>
    rw [finSumFinEquiv_apply_right]
    by_cases hh : j = v.2.1
    · subst j
      unfold slot
      rw [update_self]
      simp only [grid,full,Half.joinR,stayV hv]
      erw [update_self]
    · have he : Fin.natAdd (span r) j ≠ slot r v := by
        intro he; apply hh; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
      rw [update_of_ne he]
      simp only [grid,full,Half.joinR,stayV hv]
      erw [update_of_ne hh,Half.joinR]

variable (J : Kit K n h)

abbrev Index (r l : ℕ) := Ribbon.Index J.forest (width n r) l
abbrev Fields := J.row.Data × J.row.Data × J.col.Data
abbrev Main (K : Type) (n : ℕ) := Depot K n × Portal.Labels n × Prices n
abbrev Tools (r l : ℕ) := (Pairing K n r × Perm (n+n)) × Index J r l
abbrev Cache (r l : ℕ) := (Main K n × Lab (n+n) n) × Fields J × J.race.Data × Tools J r l

def memo (L : ℕ) (F : Pairing K n r) (b : Perm (n+n))
    (v : Depot K n) (c : Height (n+n)) (w : Bits (n+n) l) : Tools J r l :=
  ((F,b),Ribbon.load J.forest w b (grid L c F v))

def encode (L : ℕ) (F : Pairing K n r) (b : Perm (n+n)) (R : Perm n)
    (z : Thin K n (n+n)) (w : Bits (n+n) l) : Cache J r l :=
  (((z.A,z.names,z.X,z.Y),locate z.names.1),(J.row.load z.U,J.row.load z.V,J.col.load z.C),
    J.race.load (entries R L z.names.1 z.U),memo J L F b z.A z.C w)

def leftTarget (p : Wt (n+n)) (s : Cache J r l) (i : Fin n) :=
  let m := s.2.2.2
  filterPick p (s.1.1.2.2.1 i)
    (Ribbon.pick J.forest m.1.2 m.2 (row m.1.1 s.1.1.1.1 i))

theorem left_ok (hz : Kept L T p o F z) (hg : Layer.Good z.pair z.X z.Y z.U z.V z.C p q T)
    (R : Perm n) (i : Fin n) :
    Likely (fun w : Bits (n+n) l =>
      leftTarget J p (encode J L F o.1 R z w) i = chooseL L z.pair z.X p z.C i) (n+n) := by
  apply (Ribbon.pick_ok J.forest J.tall hz.kept.cols.ok
    (grid L z.C F z.A) (row F z.A.1 i)).map
  intro w hw
  have he := hz.kept.cols.result (q:=z.X i) (fun e he =>
    let hn := (present hz i e).mp he
    ⟨hn.2,hg.l hn.1⟩) hw
  refine he.trans ?_
  unfold chooseL
  congr 1
  funext e; apply propext
  rw [present hz]
  unfold Left okA
  tauto

def rightTarget (L : ℕ) (q : Wt (n+n)) (s : Cache J r l) (e : Fin (n+n)) :=
  let j := (untag e).1
  if s.1.1.2.2.2 j = q e then
    if L ≤ J.row.get s.2.1.2.1 j then Option.some j else none
  else none

theorem right_ok (hz : Kept L T p o F z) (hv : Valid D (partition K n) z.pair)
    (R : Perm n) (e : Fin (n+n)) :
    rightTarget J L q (encode J L F o.1 R z w) e = chooseR L z.pair z.Y q z.V e := by
  have ha (j : Fin n) : (Right z.pair z.Y q j e ∧ L ≤ z.V j) ↔
      (j = (untag e).1 ∧ z.Y j = q e ∧ L ≤ z.V j) := by
    simp [Right,hz.partition_eq hv,partition,and_assoc]
  simp only [rightTarget,encode,J.row.read]
  split_ifs
  · apply Eq.symm
    apply first_eq ((ha _).mpr ⟨rfl,by assumption,by assumption⟩)
    intro i hi
    rw [((ha _).mp hi).1]
  all_goals
    cases hx : chooseR L z.pair z.Y q z.V e with
    | none => rfl
    | some i =>
      obtain ⟨rfl',hi,hj⟩ := (ha _).mp (first_some hx).1
      rw [rfl'] at hi hj
      contradiction

end WLMI.Spine
end

/-! # The three possible queries, including constant-time partition lookup -/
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
variable (J : Kit K n h)

def hit (s : Cache J r l) (u : Ask n (n+n)) (e : Fin (n+n)) (j : Fin n) : Ticket n (n+n) :=
  let st := (u.1,j,e)::u.2
  match s.1.1.2.1.2 j with
  | none => .inr (.inr (.inr st))
  | Option.some f => .inl (Option.some (Option.some ((s.1.2 f).getD u.1,st)))

def test (L : ℕ) (q : Wt (n+n)) (s : Cache J r l) (u : Ask n (n+n))
    (e : Fin (n+n)) : Ticket n (n+n) :=
  match rightTarget J L q s e with
  | none => .inr (.inr (.inl (e,u)))
  | Option.some j => hit J s u e j

def decideMove (L : ℕ) (p q : Wt (n+n)) (s : Cache J r l) :
    Mode n (n+n) → Ticket n (n+n)
  | none => .inl ((first J.race s.2.2.1).map (fun i => Option.some (i,[])))
  | Option.some u => match leftTarget J p s u.1 with
    | none => .inr (.inl u)
    | Option.some e => test J L q s u e

def risk (n : ℕ) := n*(n+n)
theorem decide_ok (hz : Kept L T p o F z) (hr : Free R L z)
    (hv : Valid D (partition K n) z.pair)
    (hg : Layer.Good z.pair z.X z.Y z.U z.V z.C p q T) (u : Mode n (n+n)) :
    Likely (fun w : Bits (n+n) l =>
      decideMove J L p q (encode J L F o.1 R z w) u = ideal L p q z u) (risk n) := by
  have ha := Likely.all (l:=l) (fun i => left_ok J hz hg R i)
  rw [Fintype.card_fin] at ha
  apply ha.map
  intro w hw
  cases u with
  | none =>
    change Sum.inl ((first J.race (J.race.load (entries R L z.names.1 z.U))).map _) = _
    rw [first_ok J.race hr]
    rfl
  | some u =>
    simp only [decideMove,ideal,ticket,hw]
    cases chooseL L z.pair z.X p z.C u.1 with
    | none => rfl
    | some e =>
      simp only [test,right_ok J hz hv]
      cases chooseR L z.pair z.Y q z.V e with
      | none => rfl
      | some j =>
        simp only [testTicket,hit,encode,hitTicket,Thin.names]
        cases z.2.1.1.2 j <;> rfl

abbrev AskL (r l : ℕ) := Wt (n+n) × Cache J r l × Fin n
def queryTime (n r h l : ℕ) :=
  20000*(r+1+(outer n+1)*(inner n+1))*(h+1)^2*(l+1)

def leftCode : Build K (fun z : AskL J r l => leftTarget J z.1 z.2.1 z.2.2)
    (queryTime n r h l) := by
  apply Build.limit
  · let pc : Build K (fun z : AskL J r l => Ribbon.pick J.forest z.2.1.2.2.2.1.2
        z.2.1.2.2.2.2 (row z.2.1.2.2.2.1.1 z.2.1.1.1.1.1 z.2.2))
        (300+rowTime r (outer n) (inner n)+Ribbon.pickFee (width n r) h l) := by
      apply Build.limit
      · apply Build.seq (q:=Ribbon.pickCode J.forest)
          (f:=fun z : AskL J r l => (z.2.1.2.2.2.1.2,z.2.1.2.2.2.2,
            row z.2.1.2.2.2.1.1 z.2.1.1.1.1.1 z.2.2))
        apply Build.pair
        · scalar
        · apply Build.pair
          · scalar
          · apply Build.seq (q:=rowCode)
              (f:=fun z : AskL J r l => (z.2.1.2.2.2.1.1,z.2.1.1.1.1.1,z.2.2))
            scalar
      · omega
    apply (via (fun z i => z.2.1.1.1.2.2.1 z.2.2 ≤ z.1 i) pc (by scalar)).equal
    intro u
    unfold leftTarget; dsimp only
    cases Ribbon.pick J.forest u.2.1.2.2.2.1.2 u.2.1.2.2.2.2
      (row u.2.1.2.2.2.1.1 u.2.1.1.1.1.1 u.2.2) <;> rfl
  · unfold queryTime rowTime Ribbon.pickFee width span; ring_nf; omega

abbrev AskR (r l : ℕ) := Wt (n+n) × Cache J r l × Fin (n+n)
def rightCode (L : ℕ) : Build K (fun z : AskR J r l => rightTarget J L z.1 z.2.1 z.2.2)
    (500+100*(h+1)) := by
  apply Build.limit
  · unfold rightTarget; dsimp only
    apply Build.cond
    · chrom
    · apply Build.cond
      · apply natLE (natural L)
        apply Build.seq (q:=J.row.peek)
          (f:=fun z : AskR J r l => (z.2.1.2.1.2.1,(untag z.2.2).1))
        chrom
      · chrom
      · exact atom .nil
    · exact atom .nil
  · norm_num; omega

abbrev HitIn (r l : ℕ) := Cache J r l × Ask n (n+n) × Fin (n+n) × Fin n
def hitCode : Build K (fun z : HitIn J r l =>
    hit J z.1 z.2.1 z.2.2.1 z.2.2.2) 500 := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : HitIn J r l => z.1.1.1.2.1.2 z.2.2.2)
      (f := fun z => (Sum.inr (.inr (.inr ((z.2.1.1,z.2.2.2,z.2.2.1)::z.2.1.2))) : Ticket n (n+n)))
      (g := fun z f => (Sum.inl (Option.some (Option.some ((z.1.1.2 f).getD z.2.1.1,
        (z.2.1.1,z.2.2.2,z.2.2.1)::z.2.1.2))) : Ticket n (n+n))) _ _ _).equal _
    rotate_left 3
    · scalar
    · apply right; apply right; apply right; apply Build.push <;> scalar
    · apply left; apply Build.some; apply Build.some; apply Build.pair
      · apply getD <;> scalar
      · apply Build.push <;> scalar
    · intro z; unfold hit; cases z.1.1.1.2.1.2 z.2.2.2 <;> rfl
  · decide

abbrev TryIn (r l : ℕ) := Wt (n+n) × Cache J r l × Ask n (n+n) × Fin (n+n)
def tryCode (L : ℕ) : Build K (fun z : TryIn J r l =>
    test J L z.1 z.2.1 z.2.2.1 z.2.2.2) (1300+100*(h+1)) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : TryIn J r l => rightTarget J L z.1 z.2.1 z.2.2.2)
      (f := fun z => (Sum.inr (.inr (.inl (z.2.2.2,z.2.2.1))) : Ticket n (n+n)))
      (g := fun z j => hit J z.2.1 z.2.2.1 z.2.2.2 j) _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := rightCode J L)
        (f := fun z : TryIn J r l => (z.1,z.2.1,z.2.2.2)); scalar
    · scalar
    · apply Build.seq (q := hitCode J)
        (f := fun z : TryIn J r l × Fin n => (z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2)); scalar
    · intro z; unfold test; cases rightTarget J L z.1 z.2.1 z.2.2.2 <;> rfl
  · omega

abbrev NodeIn (r l : ℕ) := Wt (n+n) × Wt (n+n) × Cache J r l × Ask n (n+n)
def nodeCode (L : ℕ) : Build K (fun z : NodeIn J r l =>
    decideMove J L z.1 z.2.1 z.2.2.1 (Option.some z.2.2.2))
    (1700+100*(h+1)+queryTime n r h l) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : NodeIn J r l => leftTarget J z.1 z.2.2.1 z.2.2.2.1)
      (f := fun z => (Sum.inr (.inl z.2.2.2) : Ticket n (n+n)))
      (g := fun z e => test J L z.2.1 z.2.2.1 z.2.2.2 e)
      _ _ _).equal _
    rotate_left 3
    · apply Build.seq (q := leftCode J)
        (f := fun z : NodeIn J r l => (z.1,z.2.2.1,z.2.2.2.1)); scalar
    · scalar
    · apply Build.seq (q := tryCode J L) (f := fun z : NodeIn J r l × Fin (n+n) =>
        (z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2)); scalar
    · intro z; simp only [decideMove]; cases leftTarget J z.1 z.2.2.1 z.2.2.2.1 <;> rfl
  · omega

abbrev Decision (r l : ℕ) := Wt (n+n) × Wt (n+n) × Cache J r l × Mode n (n+n)
def decideCode (L : ℕ) : Build K (fun z : Decision J r l =>
    decideMove J L z.1 z.2.1 z.2.2.1 z.2.2.2) (2*queryTime n r h l) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Decision J r l => z.2.2.2)
      (f := fun z => (Sum.inl ((first J.race z.2.2.1.2.2.1).map
        (fun i => Option.some (i,([] : Stack n (n+n))))) : Ticket n (n+n)))
      (g := fun z t => decideMove J L z.1 z.2.1 z.2.2.1 (Option.some t)) _ _ _).equal _
    rotate_left 3
    · scalar
    · apply left
      apply mapO (g := fun _ (i : Fin n) => Option.some (i,([] : Stack n (n+n))))
      · apply mapO (g:=fun _ v => Prod.snd v)
        · exact (atom .snd).proj₂.proj₁.proj₂.proj₂.proj₁.seq J.race.best
        · scalar
      · exact Build.some (Build.pair (atom .snd) (atom .emptyList))
    · apply Build.seq (q := nodeCode J L)
        (f := fun z : Decision J r l × Ask n (n+n) => (z.1.1,z.1.2.1,z.1.2.2.1,z.2)); scalar
    · intro z; cases z.2.2.2 <;> rfl
  · unfold queryTime; ring_nf; omega

end WLMI.Spine
end
