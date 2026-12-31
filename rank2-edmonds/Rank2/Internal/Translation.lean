import Rank2.Internal.SackWork

/-! A zero scalar response permits a further test at the displaced
point. Witnesses lift by coordinatewise addition. The large surface
may have been constructed either by a full solve or by short moves. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Transfer Pencil

variable {K : Type} [Field K] [DecidableEq K] {m d h w t j : ℕ}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : Prop} {u : Fin m → K}
    {A : Wire} {x : A K} {p : Code A (Point m)} {M : Code A (Face m)}
    {q : Inspect A m} {Z : Code A (Point d)}

def translated (p : Code A (Point m)) : Inspect (Both A (Prediction m)) m :=
  .pair (.seq .snd .fst) (Short.plus (.seq .fst p) (.seq .snd .snd))

def translate (p : Code A (Point m)) (M : Code A (Face m)) (q : Inspect A m) : Inspect A m :=
  .cond (.isZero (M.get none none)) (.keep q (translated p)) (.pair (.flag true) p)

def translateW (m w : ℕ) := 5+(1+(w+(m*7+1)))
def translateH (h j : ℕ) := h+j+3

theorem translated_ok (hu : Cost g p x u 0 h) (hr : Resolves C (scales u) S)
    (he : a*S*b = 0) (hq : Checks g q x (moveL C S a) (advance C S) (moveR C S b) P w j) :
    Checks g (.keep q (translated p)) x a C b P (w+(m*7+1)) (translateH h j) := by
  obtain ⟨⟨s,v⟩,hv,hy⟩ := hq
  have hl := Peek.fst (A := A) (B := Prediction m) g x (s,v)
  have hh := Peek.snd (A := A) (B := Prediction m) g x (s,v)
  have ht := Short.plus_ok (hu.pull hl) (hh.right.cost (h := j) hv.low.2)
  have hf := hh.left.cost (h := j) hv.low.1
  refine ⟨_,(hv.keep (hf.pair ht)).weaken (by omega) (by unfold translateH; omega),?_⟩
  rcases hy with ⟨hs,hp⟩|⟨hs,hp⟩
  · exact .inl ⟨hs,hp⟩
  · exact .inr ⟨hs,Short.step hr he hp⟩

theorem translate_ok (hu : Cost g p x u 0 h) (hr : Resolves C (scales u) S)
    (hm : Cost g M x (Surface.point a C S b) 0 h)
    (hq : a*S*b = 0 → Checks g q x (moveL C S a) (advance C S) (moveR C S b) P w j) :
    Checks g (translate p M q) x a C b (a*S*b = 0 ∧ P)
      (translateW m w) (translateH h j) := by
  have ht : Tests g (.isZero (M.get none none)) x (a*S*b=0) 5 h :=
    Tests.make (hm.cell none none).test
      (decide_eq_true_iff.trans ⟨unit_eq_zero (z := a*S*b),fun hh => by
        change (a*S*b) () () = 0; rw [hh]; rfl⟩)
  unfold translate translateW
  refine (Checks.cond ht (P := (a*S*b=0 ∧ P)) (h := translateH h j) (r := .pair (.flag true) p)
    (fun e => (translated_ok hu hr e (hq e)).imp (fun h => ⟨e,h⟩)) ?_).weaken
    le_rfl (by unfold translateH; omega)
  intro hn
  exact ⟨_,((Cost.flag g x true).pair hu).weaken (by omega) (by unfold translateH; omega),
    .inr ⟨rfl,hr.regular,by rw [hr.res_eq]; exact hn⟩⟩

def contents (M : Code A (Face m)) : Code A (Instance m) :=
  .pair (.matrix fun _ i => M.get none (some i))
    (.pair (.matrix fun i j => M.get (some i) (some j))
      (.matrix fun i _ => M.get (some i) none))

theorem contents_ok {F : Surface m K} (hm : Cost g M x F 0 h) :
    Cost g (contents M) x (F.lhs,F.mid,F.rhs) (Read.dataW m 4) h := by
  have hl := Cost.matrix (M := F.lhs) (p := fun _ i => M.get none (some i))
    (fun _ i => hm.cell none (some i))
  have hc := Cost.matrix (M := F.mid) (p := fun i j => M.get (some i) (some j))
    (fun i j => hm.cell (some i) (some j))
  have hr := Cost.matrix (M := F.rhs) (p := fun i _ => M.get (some i) none)
    (fun i _ => hm.cell (some i) none)
  have he := hl.pair (hc.pair hr)
  rw [Book.line_card,Fintype.card_unit,max_self,max_self] at he
  exact he

def refresh (Z : Code A (Point d)) (M : Code A (Face m)) : Code A (Docket d m) :=
  .seq (.seq (.pair Z (contents M)) (prepareRaw d m)) (Docket.openF d m)

def refreshW (m : ℕ) := Read.dataW m 4 + prepareW m + Prepared.prepW m

theorem refresh_ok {F : Surface m K} (hz : Cost g Z x z 0 h) (hm : Cost g M x F 0 h)
    (hi : Function.Injective z) (h₂ : 2 ≤ h) :
    Cost g (refresh Z M) x (Docket.data z F.lhs F.mid F.rhs) (refreshW m) (cellsH h) := by
  have ht := contents_ok hm
  have hp := prepareRaw_ok (h := h) ⟨hi,hz.low⟩ ht.low.1 ht.low.2.1 ht.low.2.2
  have hx := Docket.open_ok hp.low (h₂.trans (le_max_left ..))
  exact (((hz.pair ht).seq hp).seq hx).weaken (by unfold refreshW; omega)
    (by unfold cellsH; omega)

end Rank2.Internal.Sack
