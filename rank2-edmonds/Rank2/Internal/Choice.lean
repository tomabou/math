import Rank2.Internal.Verify

/-! Checking a proposed scalar and finding the first passing scalar
among a linear prefix of the alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Scene
open Surface Transfer Pencil Frag
open Forest (Tree)

abbrev Track (d m : ℕ) := Both (Scene d m) (Point 3)
abbrev Bid (d m : ℕ) := Both (Track d m) Scalar

variable {m n d h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {M : Surface m K}
    {T : Tree (Support.all m)} {z : Fin d → K} {x : K} {r i j : Fin m}
    {u : Fin m → K} {v : Fin 3 → K}

def now (m : ℕ) : Code (Scene d m) (Face 3) :=
  .seq (.pair .arg (.lit false)) (.seq (portrait m) .snd)

def before (m : ℕ) : Code (Track d m) Flag := .seq (.seq .fst (now m)) passes

def accept (m : ℕ) : Code (Bid d m) Flag :=
  let P := (Code.fst.seq .fst : Code (Bid d m) (Scene d m))
  .seq (.pair (.seq P (now m)) (.pair (.seq .fst .snd)
    (.pair .snd (.seq (.pair P .snd) (portrait m))))) verify

def nowW (m : ℕ) := 1+portraitW m
def nowH (m h : ℕ) := max h (renderH m h)
def beforeW (m : ℕ) := nowW m + cap passes
def beforeH (m h : ℕ) := max (nowH m h) (cap passes*(nowH m h+1))
def acceptW (m : ℕ) := nowW m + portraitW m + cap verify
def acceptH (m h : ℕ) := max (nowH m h) (cap verify*(nowH m h+1))

variable (hz : Stage.Alphabet g c z) (hc : c+2 ≤ h)
    (hm : Small g h M) (hb : Stage.Bounded g h v)

omit [DecidableEq K] in
include hz hc hm in
theorem low (p : Fin m → Fin m) (r i j : Fin m) :
    Low g h (Scene d m) (pack z p M r i j) :=
  ⟨(config_low hz p).mono (by omega),hm,trivial,trivial,trivial⟩

include hz hc hm in
theorem now_ok (T : Tree (Support.all m)) (r i j : Fin m) :
    Cost g (now m) (pack z T.parent M r i j) (picture T M r i j)
      (nowW m) (nowH m h) := by
  let Y := pack z T.parent M r i j
  have h₀ : Cost g (.lit false : Code (Scene d m) Scalar) Y 0 1 h :=
    (Cost.lit (A := Scene d m) g Y false).weaken le_rfl (by omega)
  have ht := (Cost.arg (low hz hc hm T.parent r i j)).pair h₀
  obtain ⟨_,hf,_⟩ := portrait_ok z T r i j hm (x := 0) h₀.low
  rw [update_zero] at hf
  exact (ht.seq hf.right).weaken le_rfl (max_le_max (max_le le_rfl le_rfl) le_rfl)

include hz hc hm in
theorem before_ok (T : Tree (Support.all m)) (r i j : Fin m) (v : Fin 3 → K) :
    ∃ f, Cost g (before m) (pack z T.parent M r i j,v) f (beforeW m) (beforeH m h) ∧
      (f = true ↔ Hint T M r i j) := by
  have hp := Cost.fst (D := Point 3) (low hz hc hm T.parent r i j) v
  have hs := (hp.seq (now_ok hz hc hm T r i j)).weaken le_rfl
    (max_le (le_max_left _ _) (le_refl (nowH m h)))
  exact ⟨_,(hs.fixed passes).weaken (by unfold beforeW; omega) le_rfl,passes_iff T M r i j⟩

variable (hu : Phase T M.mid M.rhs u r i j n)
    (hh : Hint T M r i j) (hv : v = u ∘ Bundle.triple r i j)

include hz hc hm hb hu hh hv in
theorem accept_ok (hx : height g x ≤ c) :
    ∃ f, Cost g (accept m) ((pack z T.parent M r i j,v),x) f (acceptW m) (acceptH m h) ∧
      (f = true ↔ Move T M.mid M.rhs u (trio r i j) r x (step M.mid r x)) := by
  let Y := pack z T.parent M r i j
  have hp := Peek.fst (A := Track d m) (B := Scalar) g (Y,v) x
  have hd := hp.left.cost (low hz hc hm T.parent r i j)
  have ht := hp.right.cost (h := h) hb
  have he := (Peek.snd (A := Track d m) (B := Scalar) g (Y,v) x).cost
    (h := h) (hx.trans (by omega))
  have hl := hd.seq (now_ok hz hc hm T r i j)
  obtain ⟨f,hf,hs⟩ := portrait_ok z T r i j hm (hx.trans (by omega))
  have hr := (hd.pair he).seq hf
  have hw := (hl.pair (ht.pair (he.pair hr))).weaken le_rfl
    (by unfold nowH; omega :
      max (max h (nowH m h)) (max h (max h (max (max h h) (renderH m h)))) ≤ nowH m h)
  have h' := hw.fixed verify
  refine ⟨_,h'.weaken (by unfold acceptW; omega) le_rfl,?_⟩
  exact (verify_iff _ _ v x f).trans ((and_congr_left' hs).trans (move_iff hu hh hv x))

def trials (m : ℕ) := 112+84*m+1

def candidate (hd : trials m ≤ d) (l : Fin (trials m)) : Code (Track d m) Scalar :=
  .atIdx (.seq (.seq .fst .fst) .fst) (l.castLE hd)

def tryOne (hd : trials m ≤ d) (l : Fin (trials m)) : Code (Track d m) Flag :=
  .keep (candidate hd l) (accept m)

def seekStep (hd : trials m ≤ d) : Code (Track d m) Scalar :=
  seek (tryOne hd) (candidate hd) (.lit false)

def seekW (m : ℕ) := trials m*(2+acceptW m+1)+2

include hz hc hm hb hu hh hv in
theorem seek_ok (hd : trials m ≤ d) :
    ∃ x, Cost g (seekStep hd) (pack z T.parent M r i j,v) x (seekW m) (acceptH m h) ∧
      height g x ≤ c ∧ Move T M.mid M.rhs u (trio r i j) r x (step M.mid r x) := by
  let Y : Track d m K := (pack z T.parent M r i j,v)
  let Z := z ∘ Fin.castLE hd
  have hZ : Function.Injective Z := hz.1.comp (Fin.castLE_injective hd)
  have hp := (Peek.fst (A := Scene d m) (B := Point 3) g Y.1 Y.2).left.left.cost (h := c) hz.2
  have ha : h ≤ acceptH m h := le_max_of_le_left (le_max_left _ _)
  have he (l : Fin (trials m)) : Cost g (candidate hd l) Y (Z l) 2 c :=
    hp.get (l.castLE hd)
  have ht (l : Fin (trials m)) :
      ∃ f, Cost g (tryOne hd l) Y f (2+acceptW m) (acceptH m h) ∧
        (f = true ↔ Move T M.mid M.rhs u (trio r i j) r (Z l) (step M.mid r (Z l))) := by
    obtain ⟨f,hf,hs⟩ := accept_ok hz hc hm hb hu hh hv (x := Z l) (hz.2 _)
    exact ⟨f,((he l).keep hf).weaken le_rfl (by omega),hs⟩
  choose a ha' hm' using ht
  obtain ⟨x,hx,hf⟩ := Cost.select ha' (q := candidate hd) (v := Z)
    (fun l _ => (he l).weaken le_rfl (by omega))
    ((Cost.lit (A := Track d m) g Y false).weaken (by decide : 1 ≤ 2) (by omega))
  rw [Fintype.card_fin] at hx
  rcases hf with ⟨l,hl,rfl⟩ | ⟨hn,_⟩
  · exact ⟨_,hx,hz.2 _,(hm' l).mp hl⟩
  · obtain ⟨l,hl⟩ := pick_move hu.safe hu.witness hu.le hu.on hZ (by unfold trials; omega)
    exact False.elim (hn l ((hm' l).mpr hl))

end Rank2.Internal.Bridge.Scene
