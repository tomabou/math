import Rank2.Fast.Start

/-! With the computed root series, the scaled tree returns each requested
point evaluation. The height estimate is a polynomial of one variable. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def evaluate (r : Tree d 2 n) (q : InvProc d n) (f : Conv d n) (v : Down d n) :
    Down d n :=
  (start r q f).keep ((.pair (.seq .fst .fst)
    (.pair (.seq .fst (.seq .snd .fst)) .snd) : Code (Both (Args d n) (Point n)) _).seq v)

def evalBits (P : ℕ[X]) (b n h : ℕ) :=
  startBits P b n h + downBits P b n h (first n h)

def evalTime (n u w t v : ℕ) := 26*n+u+invTime n w t+w+v

def Evaluates (q : Down d n) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (x a : Fin n → K), Stage.Alphabet g b z → Stage.Bounded g h x → Stage.Bounded g h a →
    Meets (q.run (height g) (z,x,a)) (tests a x) w (P.eval (b+n+h))

theorem evaluate_ok {r : Tree d 2 n} {q : InvProc d n} {f : Conv d n} {l : Down d n}
    (hr : Builds r u P) (hq : Approximates q w t P) (hf : Multiplies f w P)
    (hl : Propagates l v P) (hn : 2^t = n)
    (hQ : ∀ b h : ℕ, evalBits P b n h ≤ Q.eval (b+n+h)) :
    Evaluates (evaluate r q f l) (evalTime n u w t v) Q := by
  intro K _ _ g b h z x a hz hx ha
  obtain ⟨p,hp,he,hb⟩ := start_ok hr hq hf hn hz hx ha
  have ht := hl K g b h _ n z x a p hz hx le_rfl he hb
  let y := slice n n p
  have h₀ : Meets ((.pair (.seq .fst .fst)
      (.pair (.seq .fst (.seq .snd .fst)) .snd) : Code (Both (Args d n) (Point n)) (Args d n)).run
        (height g) ((z,x,a),y)) (z,x,y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (keep_meets hp (seq_meets h₀ ht)).weaken (by unfold evalTime; omega)
    (le_trans (by unfold evalBits; omega) (hQ b h))

theorem tree_poly {α : Type} {L n h : α → ℕ} (c : ℕ) (hn : Poly L n) (hh : Poly L h) :
    Poly L (fun x => treeH c (n x) (h x)) := by
  simp only [treeH,pow_two]
  have hc := Poly.const L c
  exact (((hh.mul hc).add hc).add (Poly.const L 3)).mul (hn.mul hn)

theorem eval_poly_bound (P : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ n b h : ℕ, evalBits P b n h ≤ Q.eval (b+n+h) := by
  let L := fun x : ℕ × ℕ × ℕ => x.2.1 + x.1 + x.2.2
  have pn : Poly L (fun x => x.1) := Poly.basic (fun x => by unfold L; omega)
  have pb : Poly L (fun x => x.2.1) := Poly.basic (fun x => by unfold L; omega)
  have ph : Poly L (fun x => x.2.2) := Poly.basic (fun x => by unfold L; omega)
  have p₂ := Poly.const L 2
  have p₅ := Poly.const L 5
  have p₁ := Poly.const L 1
  have pt := tree_poly 2 pn (ph.add p₅)
  have pe := p₂.mul pn
  have pN := ((Poly.eval P ((pb.add pe).add (pt.add p₂))).add ph).add p₅
  have pu := (pt.add pe).add p₂
  have pa := pu.mul (pn.add p₁)
  have pi := ((Poly.eval P ((pb.add pn).add (pa.add p₂))).add pa).add (Poly.const L 12)
  have pf := ((ph.mul pn).add (pu.mul (pn.mono fun x => Nat.sub_le (x.1) 1))).add pn
  have ps := (pN.add pi).add (Poly.eval P ((pb.add pn).add (pf.add p₂)))
  have pd := pf.add (((pt.add pe).add p₁).mul pn)
  obtain ⟨Q,hq⟩ := ps.add (pN.add (Poly.eval P ((pb.add pn).add (pd.add p₂))))
  exact ⟨Q,fun n b h => hq (n,b,h)⟩

end Rank2.Fast

