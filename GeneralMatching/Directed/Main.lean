import GeneralMatching.Directed.NetCode

/-!
付録 A. 二成分の整数輸送と所定の双対価格。返す二つの表の一つの要素を
読むプログラムにも、それぞれ費用上界がある。
-/
namespace GM.Directed
open WM WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

abbrev Solution := Result × Offsets.Store

def tree (t : Near.Plan) (i : ℕ × ℕ × Arcs) :=
  let r := solve t (i.1,room i.2.1,supplies i.2.1,i.2.2)
  Offsets.build i.1 (i.2.2.filter (positive i.1 (room i.2.1) r))

def program (t : Near.Plan) (i : Task) : Solution :=
  let r := solve t i
  (r,tree t (i.1,i.2.1,net i.2.1 i.2.2.2 (positive i.1 i.2.1 r)))

def price (L q : ℕ) (s : Solution) (v : ℕ) := Offsets.difference L s.2 v q

namespace P

def tree (t : Near.Plan) : Code ℝ (Directed.tree t) :=
  let L := arg.fst
  let q := arg.snd.fst
  let l := arg.snd.snd
  let u := q.seq room
  let r := (L.pair (u.pair ((q.seq supplies).pair l))).seq (solve t)
  (L.pair (((L.pair u).pair (r.pair l)).seq support)).seq Offsets.P.build

def program (t : Near.Plan) : Code ℝ (Directed.program t) :=
  (solve t).extend
    (let L := arg.fst.fst
     let q := arg.fst.snd.fst
     let l := arg.fst.snd.snd.snd
     let m := ((L.pair q).pair (arg.snd.pair l)).seq net
     arg.snd.pair ((L.pair (q.pair m)).seq (tree t)))

def price : Code ℝ (fun i : (ℕ × ℕ) × Solution × ℕ =>
    Directed.price i.1.1 i.1.2 i.2.1 i.2.2) :=
  (arg.fst.fst.pair (arg.snd.fst.snd.pair (arg.snd.snd.pair arg.fst.snd))).seq Offsets.P.difference

theorem price_time (L q : ℕ) (s : Solution) (v : ℕ) :
    price.time ((L,q),s,v) ≤ 1100*(L+1)^2 := by
  have := Offsets.P.difference_time L s.2 v q
  unfold price
  scalar_time
  ring_nf at *
  omega

theorem tree_time (t : Near.Plan) (L q : ℕ) (l : Arcs) :
    (tree t).time (L,q,l) ≤ (solve t).time (L,Directed.room q,Directed.supplies q,l) +
      (3100*(L+1)^2+(302*L+430))*l.length + 200*q+300 := by
  let r := Directed.solve t (L,Directed.room q,Directed.supplies q,l)
  have ht := (Offsets.P.build_time L (l.filter (Directed.positive L (Directed.room q) r))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.length_filter_le _ _)) _)
  have hs := support_time L (Directed.room q) r l
  have := room_time q
  have := supplies_time q
  unfold tree
  scalar_time
  rw [Nat.add_mul]
  dsimp only [r] at ht hs
  omega

theorem program_time (t : Near.Plan) (L q : ℕ) (d : Changes) (l : Arcs) :
    let r := Directed.solve t (L,q,d,l)
    let m := Directed.net q l (Directed.positive L q r)
    (program t).time (L,q,d,l) ≤ (solve t).time (L,q,d,l) +
      (tree t).time (L,q,m) + (302*L+900)*l.length+160*q+300 := by
  have ht := net_time L q (Directed.solve t (L,q,d,l)) l
  unfold program
  scalar_time
  omega

end P

def total (t : Near.Plan) (L : ℕ) :=
  2*fee t L + 5000*(L+1)^2*2^L + 1000

theorem total_bound (t : Near.Plan) : Growth.Bound t.D t.degree (total t) := by
  have hh := ((((Growth.Bound.log t.D).plus 1).pow 2).times 5000).mul (Chain.pow_bound t.Dpos)
  exact ((((fee_bound t).times 2).add hh).plus 1000).cast (by unfold Near.Plan.degree; omega)

structure Solves (L q : ℕ) (d : Changes) (l : Arcs) (s : Solution) (x : Arc → ℕ) : Prop where
  best : Best d l x
  flow : ∀ i ∈ l, read L q s.1 i = x i
  canon : Canonical q l x (price L q s)

theorem Canonical.congr {q : ℕ} {l : Arcs} {x : Arc → ℕ} {p r : Price}
    (h : Canonical q l x p) (shape : Shape q l) (eq : ∀ i < q, r i = p i) :
    Canonical q l x r := by
  refine ⟨fun i hi => ?_,fun i hi hn => ?_,fun i hi => ?_,fun s hs ht hb i hi => ?_⟩
  · rw [eq _ (shape.bounds _ hi).2.1,eq _ (shape.bounds _ hi).2.2.1]
    exact h.feasible i hi
  · rw [eq _ (shape.bounds _ hi).2.1,eq _ (shape.bounds _ hi).2.2.1]
    exact h.tight i hi hn
  · rw [eq _ hi]; exact h.nonpos _ hi
  · rw [eq _ hi]; exact h.greatest _ hs ht hb _ hi

theorem Canonical.other {q : ℕ} {l : Arcs} {d : Changes} {x y : Arc → ℕ} {p : Price}
    (h : Canonical q l x p) (hx : Bal d l x) (hy : Best d l y) : TightOn l y p := by
  have both := (as_dual h.feasible h.tight).common hx hy
  intro i hi hn
  have he := List.mem_toFinset.mpr hi
  exact Prod.ext (both.first.eq i he hn) (both.second.eq i (both.first.support i he hn) hn)

theorem Canonical.unique {q : ℕ} {l : Arcs} {d : Changes} {x y : Arc → ℕ} {p r : Price}
    (h : Canonical q l x p) (k : Canonical q l y r) (hx : Best d l x) (hy : Best d l y) :
    ∀ i < q, p i = r i := by
  intro i hi
  exact toLex.injective (le_antisymm (k.greatest _ h.feasible (h.other hx.bal hy) h.nonpos _ hi)
    (h.greatest _ k.feasible (k.other hy.bal hx) k.nonpos _ hi))

theorem program_spec {t : Near.Plan} {L q : ℕ} {d : Changes} {l : Arcs}
    (good : Near.Good t L) (big : 4*room q ≤ 2^L) (h : Ready q d l) :
    (∃ x, Solves L q d l (program t (L,q,d,l)) x) ∧
      (P.program t).time (L,q,d,l) ≤ total t L := by
  have small : q < 2^L := by unfold room at big; omega
  obtain ⟨⟨x,opt,hx⟩,t₁⟩ := solve_spec good (by unfold room at big; omega) h
  let r := solve t (L,q,d,l)
  let m := net q l (positive L q r)
  have use := positive_spec hx
  have ready : Ready (room q) (supplies q) m := distance_ready h.toShape opt use
  obtain ⟨⟨y,short,hy⟩,t₂⟩ := solve_spec good big ready
  obtain ⟨p,feas,tight⟩ := price_exists short
  have can := canonical h.toShape use short.bal feas tight
  have hi : ∀ i ∈ m, src i < 2^L ∧ dst i < 2^L := by
    intro i hi
    have := ready.bounds i hi
    omega
  have eq := Offsets.recovers small hi short.bal tight (positive_spec hy)
  refine ⟨⟨x,opt,hx,can.congr h.toShape eq⟩,?_⟩
  have treeCost := P.tree_time t L q m
  have prog := P.program_time t L q d l
  have hm : m.length ≤ 2^L := by have := ready.count; omega
  have hl : l.length ≤ 2^L := by have := h.count; omega
  have grow₁ := Nat.mul_le_mul_left (3100*(L+1)^2+(302*L+430)) hm
  have grow₂ := Nat.mul_le_mul_left (302*L+900) hl
  unfold total
  change (P.program t).time (L,q,d,l) ≤ (P.solve t).time (L,q,d,l) +
    (P.tree t).time (L,q,m) + (302*L+900)*l.length+160*q+300 at prog
  generalize (2:ℕ)^L = N at small grow₁ grow₂ ⊢
  ring_nf at prog treeCost grow₁ grow₂ ⊢
  omega

end
end GM.Directed
