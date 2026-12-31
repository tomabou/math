import Rank2.Prime.Verdict

/-! Charged continuations for fixed, linear and quadratic searches, including three returned indices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}

variable {R : B K → Prop} {P : Prop}

theorem Tariff.static (T : Tariff m) {w : ℕ} (hw : w ≤ allowance) :
    Atomic.roof w h ≤ T.raise h := (Nat.mul_le_mul_right _ hw).trans (T.bits h)

theorem Tariff.scan (T : Tariff m) {c w : ℕ} (hc : c ≤ area m) (hw : w+1 ≤ allowance) :
    c * (w+1) ≤ T.time := (Nat.mul_le_mul hc hw).trans T.work

theorem Executes.branch {a b : Code A B} {t : Code A Flag}
    (ht : Tests g t x P w (Atomic.roof w h)) (hw : w+1 ≤ allowance)
    (ha : P → Executes T g h n a x R) (hb : ¬P → Executes T g h n b x R) :
    Executes T g h (1+n) (.cond t a b) x R :=
  cond ht (hw.trans T.large) (T.static (by omega)) ha hb

theorem Executes.find {I : Type} [Fintype I] [Online.Numbered I] {p : I → Code A Flag} {q : I → Code A B} {r : Code A B}
    {P : I → Prop} (hp : ∀ i, Tests g (p i) x (P i) w (Atomic.roof w h))
    (hw : w+1 ≤ allowance) (hi : Fintype.card I ≤ area m)
    (hq : ∀ i, P i → Executes T g h n (q i) x R) (hr : (∀ i, ¬P i) → Executes T g h n r x R) :
    Executes T g h (1+n) (Frag.seek p q r) x R :=
  seek hp (T.scan hi hw) (T.static (by omega)) hq hr

theorem count_one (m : ℕ) : Fintype.card (Fin m) ≤ area m := by rw [Fintype.card_fin,area];omega
theorem count_two (m : ℕ) : Fintype.card (Fin m × Fin m) ≤ area m := by
  rw [Fintype.card_prod,Fintype.card_fin,area];omega

def address (e : SelectV A m) (b : Fin m → Code A B) (o : Fin m) :=
  Frag.seek (fun i => Code.seq (.pair e (.addr i)) (Bridge.Scene.same m)) b (b o)

theorem dispatched (hl : Low g h A x) {e : SelectV A m} (he : val e x = i)
    (hc : cap e ≤ 256) {b : Fin m → Code A B} (o : Fin m)
    (hb : Executes T g h n (b i) x R) :
    Executes T g h (1+n) (address e b o) x R := by
  apply Executes.find (P := fun a => i = a) (w := 65536) _ (by decide) (count_one m)
  · rintro _ rfl; exact hb
  · exact fun hv => (hv _ rfl).elim
  intro j
  apply Atomic.test hl
  · simp only [Bridge.Scene.same,Frag.both,cap]
    omega
  rw [val_seq,val_pair,he,val_addr,Bridge.Scene.same_eq,decide_eq_true_eq]

def dispatch (o : Fin m) (p : Code A (BoolMM.Result m))
    (q : Fin m → Fin m → Fin m → Code A B) (r : Code A B) :=
  p.keep (.cond (.seq .snd .fst)
    (address (.seq (.seq .snd .snd) .fst) (fun i =>
      address (.seq (.seq (.seq .snd .snd) .snd) .fst) (fun j =>
        address (.seq (.seq (.seq .snd .snd) .snd) .snd)
          (fun k => .seq .fst (q i j k)) o) o) o)
    (.seq .fst r))

theorem dispatch_ok {p : Code A (BoolMM.Result m)}
    {q : Fin m → Fin m → Fin m → Code A B} {r : Code A B} {f : BoolMM.Test m}
    (o : Fin m) (hl : Low g h A x) (hp : Executes T g h l p x (BoolMM.Found f))
    (hq : ∀ i j k, f i j k → Executes T g (T.horizon l h) n (q i j k) x R)
    (hr : (∀ i j k, ¬f i j k) → Executes T g (T.horizon l h) n r x R) :
    Executes T g h (l+(1+(1+(1+(1+n))))) (dispatch o p q r) x R := by
  apply hp.keep
  intro y hy hlow
  have hx := hl.mono (T.wide l _)
  have he : Low g (T.horizon l h) (Both A (BoolMM.Result m)) (x,y) := ⟨hx,hlow⟩
  have hs := Cost.fst (D := BoolMM.Result m) hx y
  apply Executes.branch (P := y.1 = true) (w := 3) (Atomic.test he (by simp only [cap]; decide) Iff.rfl) (by decide)
  · intro ht
    exact dispatched he (i := y.2.1) rfl (by simp only [cap];decide) o <|
      dispatched he (i := y.2.2.1) rfl (by simp only [cap];decide) o <|
      dispatched he (i := y.2.2.2) rfl (by simp only [cap];decide) o <|
      Executes.via hs (hq _ _ _ (hy.1 ht))
  intro ht
  exact (Executes.via hs (hr (hy.2 (Bool.eq_false_iff.mpr ht)))).mono (by omega)

end Rank2.Prime
