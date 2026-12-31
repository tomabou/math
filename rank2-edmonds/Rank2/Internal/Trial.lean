import Rank2.Internal.View

/-! One aligned coordinate choice. The avoid routine sees a linear
list of sextics. The final scan checks just one chart per vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.View
open Run Polynomial Frag

variable {A : Wire} {m d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {w h l c : ℕ} {D : View A m} {x : A K} {p : Fin m → Fin m}
    {M N : Surface m K} {u v : Fin m → K} {z : Fin d → K}
    {q : Fast.Avoid d (count m) 6} {P : ℕ[X]}

def select (D : View A m) (q : Fast.Avoid d (count m) 6) (Z : Code A (Point d)) (r : Fin m) :=
  Code.seq (.pair Z (D.formulas r)) q

def selectH (P : ℕ[X]) (m c h : ℕ) :=
  max (max c (formulaH h)) (max c (P.eval (c+count m+formulaH h)))

theorem Ready.select (hD : D.Ready g x p M N u v w h)
    {Z : Code A (Point d)} (hZ : Cost g Z x z 0 c) (hz : Stage.Alphabet g c z)
    (hq : Fast.Avoids q l P) (r : Fin m) :
    ∃ t, Cost g (D.select q Z r) x t (formulaW m w+l) (selectH P m c h) ∧
      t ∈ Set.range z ∧ Protected p r M N u v t := by
  have ht := hD.formulas r
  obtain ⟨t,hr,he,ha⟩ := hq K g c (formulaH h) z (tests p r M N u v) hz ht.low
  have hu : height g t ≤ c := by obtain ⟨i,rfl⟩ := he; exact hz.2 i
  exact ⟨t,⟨(Code.seq_meets (hZ.pair ht).run hr).weaken (by omega)
    (by unfold selectH; omega),hu.trans (by unfold selectH; omega)⟩,he,all_survive ha⟩

abbrev Found (m : ℕ) := Both Flag (Addr (Fin m))
def missed : Code ChartPoly.Payload Flag := opposite Sheet.passed

def check (D : View A m) (r : Fin m) (t : Code A Scalar) (i : Fin m) : Code A Flag :=
  .seq (.pair (.sub t (D.base.atIdx r)) (D.edge r i)) missed

def scan (D : View A m) (r : Fin m) (t : Code A Scalar) : Code A (Found m) :=
  seek (D.check r t) (fun i => .pair (.flag true) (.addr i)) (.pair (.flag false) (.addr r))

def checkW (w : ℕ) := 3 + Read.partW w + cap missed
def scanW (m w : ℕ) := m * (checkW w + 1) + 2
def scanH (h : ℕ) := max (2*h+3) (cap missed * (2*h+4))

theorem missed_iff (L : Surface 3 K) (t : K) :
    val missed (t,L) = true ↔ ¬ Pass (L.update 0 t) := by
  rw [missed,val_opposite,Sheet.passed_iff]

theorem Ready.check (hD : D.Ready g x p M N u v w h)
    {s : Code A Scalar} {t : K} (ht : Cost g s x t 0 h) (r i : Fin m) :
    ∃ f, Cost g (D.check r s i) x f (checkW w) (scanH h) ∧
      (f = true ↔ ¬ EdgePass M p r (t-u r) i) := by
  have he := ((ht.sub (hD.base.get r)).pair (hD.edge r i)).weaken le_rfl
    (by omega : max (h+h+3) h ≤ 2*h+3)
  have hc := he.fixed missed
  exact ⟨_,hc,missed_iff _ _⟩

theorem Ready.scan (hD : D.Ready g x p M N u v w h)
    {s : Code A Scalar} {t : K} (ht : Cost g s x t 0 h) (r : Fin m) :
    ∃ (f : Bool) (i : Fin m), Cost g (D.scan r s) x (f,i) (scanW m w) (scanH h) ∧
      ((f = true ∧ ¬ EdgePass M p r (t-u r) i) ∨
       (f = false ∧ ∀ j, EdgePass M p r (t-u r) j)) := by
  choose a ha he using hD.check ht r
  have out (i : Fin m) (b : Bool) :
      Cost g (.pair (.flag b) (.addr i)) x (b,i) 2 (scanH h) :=
    ((Cost.flag g x b).pair (Cost.addr g x i)).weaken le_rfl (Nat.zero_le _)
  obtain ⟨⟨f,i⟩,hc,hf⟩ := Cost.select ha (q := fun j => .pair (.flag true) (.addr j))
    (v := fun j => (true,j)) (fun j _ => out j true) (out r false)
  rw [Fintype.card_fin] at hc
  refine ⟨f,i,hc,?_⟩
  rcases hf with ⟨j,hj,hh⟩ | ⟨hj,hh⟩
  · cases hh; exact Or.inl ⟨rfl,(he _).mp hj⟩
  · cases hh; exact Or.inr ⟨rfl,fun j => by_contra (fun hn => hj j ((he j).mpr hn))⟩

end Rank2.Internal.Bridge.View
