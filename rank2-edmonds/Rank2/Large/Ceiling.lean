import Rank2.Large.Tame

/-! Numerical height envelope for the full trial, independent of the
row dimensions and the colour classes. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Tame
open Matrix Module Run Code Scheme Polynomial

variable {α : Type} {L m n h b c v d f q t z H G N W F T D : α → ℕ}

def queryHeight (P : ℕ[X]) (d m q t T D N W f n H G b h v : ℕ) :=
  let a := roof n H G h 21
  let e := roof t T D h 9
  let u := e + a + max 2 (max (judgeH P d b a t W T D) (Bank.sendH N t T D f v))
  let s := Row.increment t (imageB t T D (Reporter.base P d b a t W)) +
    Row.increment n (roof n H G h 22)
  let w := vol (m*2+1) h + q*s
  let p := Reporter.upper P d b a t W T D w + Site.carryPeak n H G h (w+s)
  2 + u + (e + max a 2 + p)

theorem query (P : ℕ[X])
    (hd : Poly L d) (hm : Poly L m) (hq : Poly L q)
    (ht : Poly L t) (hT : Poly L T) (hD : Poly L D) (hN : Poly L N)
    (hW : Poly L W) (hf : Poly L f)
    (hn : Poly L n) (hH : Poly L H) (hG : Poly L G)
    (hb : Poly L b) (hh : Poly L h) (hv : Poly L v) :
    Poly L (fun a => queryHeight P (d a) (m a) (q a) (t a) (T a) (D a) (N a)
      (W a) (f a) (n a) (H a) (G a) (b a) (h a) (v a)) := by
  have h₂ := Poly.const L 2
  have ha := stages hn hH hG hh 21
  have he := stages ht hT hD hh 9
  have hu := (he.add ha).add (hull h₂ (hull (judge P hd hb ha ht hW hT hD)
    (send hN ht hT hD hf hv)))
  have hbase := ((test P hd hb ha ht hW).add ha).add h₂
  have hs := (increment ht (stages ht hT hD hbase 7)).add
    (increment hn (stages hn hH hG hh 22))
  have hw := (((hm.mul h₂).add (Poly.const L 1)).volume hh).add (hq.mul hs)
  have hc := hull (stages hn hH hG ((hh.add (hw.add hs)).add h₂) 23) h₂
  have hp := (reporter P hd hb ha ht hW hT hD hw).add hc
  exact (h₂.add hu).add ((he.add (hull ha h₂)).add hp)

def ceiling (P Q : ℕ[X]) (d m q t T D N W f F R n H G z b : ℕ) :=
  let a := roof N F R b 5
  let l := Residual.scalarH N a + 2
  let v := b + Scheme.freshBound t l
  let u := roof n H G b 13
  let h := u + l + chartBound (m*2) v
  let test := queryHeight P d m q t T D N W f n H G b h v
  let point := Site.pointPeak Q P d b h z n H G b N
  let inspect := max (max u test) point
  let low := Residual.peak N f b
  let high := Residual.peak N f v
  let beginPeak := max (max low (max a 2)) (Zones.guideH N a)
  let check := max low (max (Zones.guideH N a) (Dense.peak N b))
  let roll := max low high
  let build := max 2 (max beginPeak (max (max low (high+2)) roll))
  max build (max (max inspect (max check roll)) (roof N F R b 6))

theorem total {R : α → ℕ} (P Q : ℕ[X])
    (hd : Poly L d) (hm : Poly L m) (hq : Poly L q)
    (ht : Poly L t) (hT : Poly L T) (hD : Poly L D) (hN : Poly L N)
    (hW : Poly L W) (hf : Poly L f) (hF : Poly L F) (hR : Poly L R)
    (hn : Poly L n) (hH : Poly L H) (hG : Poly L G) (hz : Poly L z) (hb : Poly L b) :
    Poly L (fun a => ceiling P Q (d a) (m a) (q a) (t a) (T a) (D a) (N a)
      (W a) (f a) (F a) (R a) (n a) (H a) (G a) (z a) (b a)) := by
  have h₂ := Poly.const L 2
  have ha := stages hN hF hR hb 5
  have hl := (scalar hN ha).add h₂
  have hv := hb.add ((h₂.add (chart ht hl)).add (Poly.const L 3))
  have hu := stages hn hH hG hb 13
  have hh := (hu.add hl).add (chart (hm.mul h₂) hv)
  have hj := query P hd hm hq ht hT hD hN hW hf hn hH hG hb hh hv
  have hp := contact Q P hd hb hh hz hn hH hG hN
  have hi := hull (hull hu hj) hp
  have hlow := residual hN hf hb
  have hhigh := residual hN hf hv
  have hbegin := hull (hull hlow (hull ha h₂)) (guide hN ha)
  have hcheck := hull hlow (hull (guide hN ha) (dense hN hb))
  have hroll := hull hlow hhigh
  have hbuild := hull h₂ (hull hbegin (hull (hull hlow (hhigh.add h₂)) hroll))
  exact hull hbuild (hull (hull hi (hull hcheck hroll)) (stages hN hF hR hb 6))

def fineHeight (G : ℕ) (P Q : ℕ[X]) (r d m b : ℕ) :=
  ceiling P Q d m (r^16) (r^17) (r^18) (G*(4*r^17))
    (r^3201) (r^2479) (r^3202) (r^3202) (G*(4*r^3201))
    (r^2478) (r^2479) (G*(4*r^2478)) (r^33) b

theorem trial (G : ℕ) (P Q : ℕ[X]) :
    ∃ S : ℕ[X], ∀ r d m b, fineHeight G P Q r d m b ≤ S.eval (b+d+m+r) := by
  let L : ℕ × ℕ × ℕ × ℕ → ℕ := fun u => u.2.2.2+u.2.1+u.2.2.1+u.1
  have hr : Poly L Prod.fst := Poly.basic (by intro u; dsimp [L]; omega)
  have hd : Poly L (fun u => u.2.1) := Poly.basic (by intro u; dsimp [L]; omega)
  have hm : Poly L (fun u => u.2.2.1) := Poly.basic (by intro u; dsimp [L]; omega)
  have hb : Poly L (fun u => u.2.2.2) := Poly.basic (by intro u; dsimp [L]; omega)
  have hG (i : ℕ) := (Poly.const L G).mul ((Poly.const L 4).mul (power hr i))
  obtain ⟨S,hS⟩ := total P Q hd hm (power hr 16) (power hr 17) (power hr 18) (hG 17)
    (power hr 3201) (power hr 2479) (power hr 3202) (power hr 3202) (hG 3201)
    (power hr 2478) (power hr 2479) (hG 2478) (power hr 33) hb
  exact ⟨S,fun r d m b => hS (r,d,m,b)⟩

end Rank2.Large.Tame
