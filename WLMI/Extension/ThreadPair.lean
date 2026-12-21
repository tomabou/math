import WLMI.Language.Skeleton
import WLMI.Extension.Plug
import WLMI.Extension.ThreadTime

/-! # Embedding the input field respects every primitive -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {K L X X' Y Y' Z Z' U U' : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {I : Link X X'} {J : Link Y Y'} {H : Link Z Z'} {G : Link U U'} {S : Link K L} {n : ℕ}

def graph (ι : K →+* L) : Link K L := base fun x y => ι x = y

theorem Atomic.ticks {f : X → Y} {g : X' → Y'} {a : Atom K f} {b : Atom L g}
    (h : Atomic S I J a b) : a.ticks = b.ticks := by
  cases h <;> rfl

private theorem opt_refl [Plain X] {a : Option X} : opt same a a := by
  cases a
  · exact .none
  · exact .some rfl

private theorem sum_refl [Plain X] [Plain Y] {a : X ⊕ Y} : sum same same a a := by
  cases a
  · exact .inl rfl
  · exact .inr rfl

theorem Atomic.eval (ι : K →+* L) {f : X → Y} {g : X' → Y'} {a : Atom K f} {b : Atom L g}
    (h : Atomic (graph ι) I J a b) {x : X} {x' : X'} (hx : I x x') : J (f x) (g x') := by
  cases h with
  | copy => exact hx
  | fst => exact hx.1
  | snd => exact hx.2
  | nil => exact .none
  | some => exact .some hx
  | left => exact .inl hx
  | right => exact .inr hx
  | emptyList => exact .nil
  | push => exact .cons hx.1 hx.2
  | pop =>
    cases hx with
    | nil => exact .none
    | cons hy hl => exact .some ⟨hy,hl⟩
  | read =>
    simp only [pair] at hx
    dsimp only
    rw [hx.2]; exact hx.1 _
  | colors =>
    rintro ⟨i,_|_⟩
    · exact (hx i).1
    · exact (hx i).2
  | entries => exact fun i => ⟨hx (i,false),hx (i,true)⟩
  | inside _ => cases hx; exact opt_refl
  | separate => cases hx; exact sum_refl
  | kzero => exact map_zero ι
  | kone => exact map_one ι
  | kadd => exact (map_add ι _ _).trans (congrArg₂ (·+·) hx.1 hx.2)
  | ksub => exact (map_sub ι _ _).trans (congrArg₂ (·-·) hx.1 hx.2)
  | kmul => exact (map_mul ι _ _).trans (congrArg₂ (·*·) hx.1 hx.2)
  | kinv => exact (map_inv₀ ι _).trans (congrArg Inv.inv hx)
  | test =>
    change ι x = x' at hx
    subst x'
    simp only [map_eq_zero]
    rfl
  | pack | unpack => exact hx
  | combine => exact congrArg finProdFinEquiv (Prod.ext hx.1 hx.2)
  | feq | fle | nadd | nmul | ndiv | nmod | nsub | neq | nle
  | iadd | isub | ile | add | sub | rtimes | lt | le =>
    dsimp only
    rw [hx.1,hx.2]
    rfl
  | val | quotient | rem | front | back | rinv => cases hx; rfl
  | _ => rfl

end WLMI.Twin
end

/-! # Simultaneous semantics, including the time of the chosen branches -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {K L X X' Y Y' Z Z' U U' : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {I : Link X X'} {J : Link Y Y'} {H : Link Z Z'} {G : Link U U'} {S : Link K L} {n : ℕ}

abbrev Result (J : Link Y Y') (a : Y × ℕ) (b : Y' × ℕ) := J a.1 b.1 ∧ a.2 = b.2

theorem add {a : Y × ℕ} {b : Y' × ℕ} {i j : ℕ} (he : i = j) (h : Result J a b) :
    Result J (addCost i a) (addCost j b) := ⟨h.1,congrArg₂ Nat.add he h.2⟩

theorem table {f : Fin n → Y × ℕ} {g : Fin n → Y' × ℕ} (h : ∀ i, Result J (f i) (g i)) :
    Result (vec (Fin n) J) (tableRun f) (tableRun g) := by
  refine ⟨fun i => (h i).1,?_⟩
  simp only [tableRun,(h _).2]

theorem stream {f : Y → (Z × Y) × ℕ} {g : Y' → (Z' × Y') × ℕ}
    (h : ∀ a b, J a b → Result (pair H J) (f a) (g b)) (n : ℕ)
    {a : Y} {b : Y'} (e : J a b) : Result (vec (Fin n) H) (streamRun f n a) (streamRun g n b) := by
  induction n generalizing a b with
  | zero => exact ⟨fun i => i.elim0,rfl⟩
  | succ n ih =>
    have ha := h a b e
    have hb := ih ha.1.2
    simp only [streamRun]
    refine ⟨?_,by rw [ha.2,hb.2]⟩
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact ha.1.1
    | succ i => simp only [Fin.cons_succ]; exact hb.1 i

theorem fold {f : Fin n → Y → Y × ℕ} {g : Fin n → Y' → Y' × ℕ}
    (h : ∀ i a b, J a b → Result J (f i a) (g i b)) (v : List (Fin n))
    {a : Y × ℕ} {b : Y' × ℕ} (e : Result J a b) :
    Result J (foldRun f a v) (foldRun g b v) := by
  induction v with
  | nil => exact e
  | cons i _ ih =>
    exact add (congrArg (·+3) ih.2) (h i _ _ ih.1)

theorem unwind {f : U → List U → Y → Y × ℕ} {g : U' → List U' → Y' → Y' × ℕ}
    (h : ∀ u v x y a b, G u v → stack G x y → J a b → Result J (f u x a) (g v y b))
    {s : List U} {t : List U'} (hs : stack G s t) {a : Y} {b : Y'} (e : J a b) :
    Result J (unwindRun f s a) (unwindRun g t b) := by
  induction hs generalizing a b with
  | nil => exact ⟨e,rfl⟩
  | cons hx ht ih =>
    have ha := h _ _ _ _ _ _ hx ht e
    exact add (congrArg (·+3) ha.2) (ih ha.1)

theorem loop {f : Y → (Y ⊕ Z) × ℕ} {g : Y' → (Y' ⊕ Z') × ℕ}
    (h : ∀ a b, J a b → Result (sum J H) (f a) (g b)) (n : ℕ)
    {a : Y} {b : Y'} (e : J a b) :
    Result (opt H) (loopRun f n a) (loopRun g n b) := by
  induction n generalizing a b with
  | zero => exact ⟨.none,rfl⟩
  | succ n ih =>
    have ha := h a b e
    simp only [loopRun]
    apply add (congrArg (·+3) ha.2)
    have hv := ha.1
    generalize (f a).1 = x, (g b).1 = y at hv ⊢
    cases hv with
    | inl hv => exact ih hv
    | inr hv => exact ⟨.some hv,rfl⟩

theorem Program.eval (ι : K →+* L) {a : Cmd K X Y} {b : Cmd L X' Y'}
    (p : Program (graph ι) I J a b) {x : X} {y : X'} (h : I x y) :
    Result J (a.run x) (b.run y) := by
  induction p with
  | atom hc => exact ⟨hc.eval ι h,hc.ticks⟩
  | seq _ _ hc ha => exact add (hc h).2 (ha (hc h).1)
  | pair _ _ hc ha =>
    simp only [Cmd.run]
    exact ⟨⟨(hc h).1,(ha h).1⟩,by rw [(hc h).2,(ha h).2]⟩
  | branch _ _ _ hc ha hb =>
    simp only [Cmd.run]
    apply add (congrArg (·+1) (hc h).2)
    rw [(hc h).1]
    split
    · exact ha h
    · exact hb h
  | @option _ _ _ _ _ _ _ _ _ c d _ _ _ _ _ _ _ hc ha hb =>
    simp only [Cmd.run]
    apply add (congrArg (·+2) (hc h).2)
    have he := (hc h).1
    generalize (c.run _).1 = u, (d.run _).1 = v at he ⊢
    cases he with
    | none => exact ha h
    | some hy => exact hb ⟨h,hy⟩
  | @sum _ _ _ _ _ _ _ _ _ _ _ _ c d _ _ _ _ _ _ _ hc ha hb =>
    simp only [Cmd.run]
    apply add (congrArg (·+2) (hc h).2)
    have he := (hc h).1
    generalize (c.run _).1 = u, (d.run _).1 = v at he ⊢
    cases he with
    | inl hy => exact ha ⟨h,hy⟩
    | inr hy => exact hb ⟨h,hy⟩
  | table n _ hc =>
    simp only [Cmd.run]
    exact Twin.table (fun i => hc ⟨h,rfl⟩)
  | stream n _ _ hc ha =>
    simp only [Cmd.run]
    apply add (congrArg (·+1) (hc h).2)
    exact Twin.stream (fun _ _ he => ha ⟨h,he⟩) n (hc h).1
  | fold n _ _ hc ha =>
    simp only [Cmd.run]
    refine add rfl (Twin.fold ?_ _ (hc h))
    exact fun i _ _ he => ha ⟨h,rfl,he⟩
  | unwind _ _ _ hc ha hb =>
    simp only [Cmd.run]
    apply add (by rw [(hc h).2,(ha h).2])
    refine Twin.unwind ?_ (hc h).1 (ha h).1
    exact fun _ _ _ _ _ _ he ht hv => hb ⟨h,he,ht,hv⟩
  | repeatUntil n _ _ hc ha =>
    simp only [Cmd.run]
    apply add (congrArg (·+1) (hc h).2)
    exact loop (fun _ _ he => ha ⟨h,he⟩) n (hc h).1
  | alarm n _ hc =>
    simp only [Cmd.run,(hc h).2]
    split
    · exact ⟨.some (hc h).1,rfl⟩
    · exact ⟨.none,rfl⟩

open LV

theorem Joint.gives (ι : K →+* L) {p : Jet K X Y} {q : Jet L X' Y'}
    (h : Joint (graph ι) I J p q) {x : X} {y : X'} (hx : I x y)
    {l b t : ℕ} {P : Y → Prop} {Q : Y' → Prop} (hp : p.Gives l x b t P)
    (hq : ∀ u v, J u v → P u → Q v) : q.Gives l y b t Q := by
  let _ := p.tape.space
  let _ := q.tape.space
  obtain ⟨e,he⟩ := h.tape.matching
  have hu : Usually (2^l) (fun w : p.Space => Q (q.run y (e w)).1 ∧ (q.run y (e w)).2 ≤ t) b := by
    apply Usually.map hp
    intro w hw
    have ht : Result J (p.run x w) (q.run y (e w)) := h.body.eval ι ⟨hx,he w⟩
    exact ⟨hq _ _ ht.1 hw.1,ht.2 ▸ hw.2⟩
  unfold Usually at hu
  rw [Fintype.card_congr e,mass_equiv e] at hu
  simp only [Equiv.apply_symm_apply] at hu
  exact hu

end WLMI.Twin
end

/-! # Synchronization by counted delays -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {K L X X' Y Y' Z Z' U U' : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {I : Link X X'} {J : Link Y Y'} {H : Link Z Z'} {G : Link U U'} {S : Link K L} {n : ℕ}

theorem Program.delay {a : Cmd K X Y} {b : Cmd L X' Y'} (h : Program S I J a b) (n : ℕ) :
    Program S I J (a.delay n) (b.delay n) :=
  Proofs.WLMI.Model.Cmd.delay S I J a b h n

end WLMI.Twin
end

/-! # Common syntax with a runtime parameter -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {K L X X' Y Y' Z Z' U U' : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  {I : Link X X'} {J : Link Y Y'} {H : Link Z Z'} {G : Link U U'} {S : Link K L} {n : ℕ}

variable {A B : Type} [Field A] [Field B] [DecidableEq A] [DecidableEq B]
  {R : Link A B} {D D' : Type} {W : Link D D'} {s : Param K A D} {s' : Param L B D'}

theorem Atomic.thread {f : X → Y} {g : X' → Y'} {a : Atom A f} {b : Atom B g}
    (h : Atomic R I J a b) (hs : Records.WLMI.Model.Param S R W s s') :
    Program S (Twin.pair W I) J (s.unit a) (s'.unit b) := by
  obtain ⟨hkzero,hkone,hkadd,hksub,hkmul,hkinv,htest,_⟩ := hs
  cases h with
  | copy => exact .seq (.atom .snd) (.atom .copy)
  | fst => exact .seq (.atom .snd) (.atom .fst)
  | snd => exact .seq (.atom .snd) (.atom .snd)
  | nil => exact .seq (.atom .snd) (.atom .nil)
  | some => exact .seq (.atom .snd) (.atom .some)
  | left => exact .seq (.atom .snd) (.atom .left)
  | right => exact .seq (.atom .snd) (.atom .right)
  | emptyList => exact .seq (.atom .snd) (.atom .emptyList)
  | push => exact .seq (.atom .snd) (.atom .push)
  | pop => exact .seq (.atom .snd) (.atom .pop)
  | read => exact .seq (.atom .snd) (.atom .read)
  | colors => exact .seq (.atom .snd) (.atom .colors)
  | entries => exact .seq (.atom .snd) (.atom .entries)
  | len => exact .seq (.atom .snd) (.atom .len)
  | feq => exact .seq (.atom .snd) (.atom .feq)
  | fle => exact .seq (.atom .snd) (.atom .fle)
  | val => exact .seq (.atom .snd) (.atom .val)
  | index i => exact .seq (.atom .snd) (.atom (.index i))
  | inside i => exact .seq (.atom .snd) (.atom (.inside i))
  | front => exact .seq (.atom .snd) (.atom .front)
  | back => exact .seq (.atom .snd) (.atom .back)
  | separate => exact .seq (.atom .snd) (.atom .separate)
  | combine => exact .seq (.atom .snd) (.atom .combine)
  | quotient => exact .seq (.atom .snd) (.atom .quotient)
  | rem => exact .seq (.atom .snd) (.atom .rem)
  | nzero => exact .seq (.atom .snd) (.atom .nzero)
  | oneNat => exact .seq (.atom .snd) (.atom .oneNat)
  | nadd => exact .seq (.atom .snd) (.atom .nadd)
  | nmul => exact .seq (.atom .snd) (.atom .nmul)
  | ndiv => exact .seq (.atom .snd) (.atom .ndiv)
  | nmod => exact .seq (.atom .snd) (.atom .nmod)
  | nsub => exact .seq (.atom .snd) (.atom .nsub)
  | neq => exact .seq (.atom .snd) (.atom .neq)
  | nle => exact .seq (.atom .snd) (.atom .nle)
  | izero => exact .seq (.atom .snd) (.atom .izero)
  | ionem => exact .seq (.atom .snd) (.atom .ionem)
  | iadd => exact .seq (.atom .snd) (.atom .iadd)
  | isub => exact .seq (.atom .snd) (.atom .isub)
  | ile => exact .seq (.atom .snd) (.atom .ile)
  | kzero => exact hkzero _
  | kone => exact hkone _
  | kadd => exact hkadd
  | ksub => exact hksub
  | kmul => exact hkmul
  | kinv => exact hkinv
  | test => exact htest
  | zero => exact .seq (.atom .snd) (.atom .zero)
  | one => exact .seq (.atom .snd) (.atom .one)
  | add => exact .seq (.atom .snd) (.atom .add)
  | sub => exact .seq (.atom .snd) (.atom .sub)
  | rtimes => exact .seq (.atom .snd) (.atom .rtimes)
  | rinv => exact .seq (.atom .snd) (.atom .rinv)
  | le => exact .seq (.atom .snd) (.atom .le)
  | lt => exact .seq (.atom .snd) (.atom .lt)
  | pack => exact .seq (.atom .snd) (.atom .pack)
  | unpack => exact .seq (.atom .snd) (.atom .unpack)
  | yes => exact .seq (.atom .snd) (.atom .yes)
  | no => exact .seq (.atom .snd) (.atom .no)

theorem Program.wrap {a : Cmd K X Y} {b : Cmd L X' Y'} (h : Program S I J a b) :
    Program S I J a.wrap b.wrap := h.delay 2

theorem Program.reorder {a : Cmd K (D × X × Y) Z} {b : Cmd L (D' × X' × Y') Z'}
    (h : Program S (Twin.pair W (Twin.pair I J)) H a b) :
    Program S (Twin.pair (Twin.pair W I) J) H a.reorder b.reorder :=
  Proofs.WLMI.Model.Cmd.reorder S I J H W a b h

theorem Program.feed {a : Cmd K (D × X × Y) Z} {b : Cmd L (D' × X' × Y') Z'}
    (h : Program S (Twin.pair W (Twin.pair I J)) H a b) (u : ℕ) :
    Program S (Twin.pair (Twin.pair W I) J) H (a.feed u) (b.feed u) := h.wrap.reorder.delay _

theorem Program.thread {a : Cmd A X Y} {b : Cmd B X' Y'} (h : Program R I J a b)
    (hs : Records.WLMI.Model.Param S R W s s') (u : ℕ) :
    Program S (Twin.pair W I) J (a.thread s u) (b.thread s' u) := by
  induction h with
  | atom hc =>
    rw [Cmd.thread,Cmd.thread,hc.ticks]
    exact Proofs.WLMI.Model.Cmd.uniform _ _ _ _ _ (hc.thread hs) _ _
  | seq _ _ ih ig => exact .seq (.pair (.atom .fst) ih) ig
  | pair _ _ ih ig => exact (ih.wrap.pair ig.wrap).delay _
  | branch _ _ _ ih ia ib => exact (ih.wrap.branch ia.wrap ib.wrap).delay _
  | option _ _ _ ih ia ib => exact (ih.wrap.option (ia.wrap.delay _) ib.wrap.reorder).delay _
  | sum _ _ _ ih ia ib => exact (ih.wrap.sum ia.wrap.reorder ib.wrap.reorder).delay _
  | table n _ ih => exact (Program.table n (ih.feed _)).delay _
  | stream n _ _ ih ig => exact (Program.stream n ih.wrap (ig.feed _)).delay _
  | fold n _ _ ih ig => exact (Program.fold n ih.wrap (ig.feed _)).delay _
  | unwind _ _ _ ih ia ib => exact (ih.wrap.unwind ia.wrap (ib.feed _)).delay _
  | repeatUntil n _ _ ih ig => exact (Program.repeatUntil n ih.wrap (ig.feed _)).delay _
  | alarm n _ ih => exact (Program.alarm _ ih.wrap).delay _

open LV

def pass (s : Param K A D) (u : ℕ) (p : Jet A X Y) : Jet K (X × D) Y :=
  ⟨p.Space,p.tape,.seq (.pair (.seq (.atom .fst) (.atom .snd))
    (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd))) (p.body.thread s u).wrap⟩

theorem Joint.pass {p : Jet A X Y} {q : Jet B X' Y'} (h : Joint R I J p q)
    (hs : Records.WLMI.Model.Param S R W s s') (u : ℕ) :
    Joint S (Twin.pair I W) J (Twin.pass s u p) (Twin.pass s' u q) :=
  ⟨h.rel,h.tape,.seq (.pair (.seq (.atom .fst) (.atom .snd))
    (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd))) (h.body.thread hs u).wrap⟩

theorem passed {p : Jet A X Y} {z : D} {x : X} {l b t u : ℕ} {P : Y → Prop}
    (hs : s.Spec u z) (hp : p.Gives l x b t P) :
    (pass s u p).Gives l (x,z) b (pace u*t+7) P := by
  let _ := p.tape.space
  apply Usually.map hp
  intro w hw
  change P (addCost 7 ((p.body.thread s u).wrap.run (z,x,w))).1 ∧
    (addCost 7 ((p.body.thread s u).wrap.run (z,x,w))).2 ≤ _
  rw [Cmd.thread_run hs]
  exact ⟨hw.1,le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw.2) _) (Nat.add_comm ..).le⟩

end WLMI.Twin
end
