import GeneralMatching.Opening.TableCode

/-! 旧所属と新所属を引いてラベル列を作る。探索木から参照するのは二本の辺だけである。 -/
namespace GM.Opening.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

abbrev PairIn := (ℕ × Files × Atlas × Atlas) × ℕ × ℕ × ℕ
abbrev PlanIn := (Context × State × ℕ) × Ports × Atlas

def across : Code ℝ (fun x : ℕ × Files × Atlas × ℕ × ℕ =>
    Opening.across x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let n := arg.fst
  let t := arg.snd.snd.fst
  let w := (n.pair (arg.snd.fst.pair arg.snd.snd.snd.fst)).seq Search.P.load
  (n.pair (t.pair (w.fst.pair (w.snd.fst.pair arg.snd.snd.snd.snd)))).seq Owner.P.side

def crossings : Code ℝ (fun x : PairIn =>
    Opening.crossings x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let n := arg.fst.fst
  let data := arg.fst.snd.fst
  let t := arg.fst.snd.snd.fst
  let u := arg.fst.snd.snd.snd
  let z := arg.snd.fst
  let e := arg.snd.snd.fst
  let f := arg.snd.snd.snd
  let k := (n.pair (data.pair (t.pair (e.pair z)))).seq across
  let i := (n.pair (data.pair (t.pair (f.pair z)))).seq across
  let a := (n.pair (data.pair (u.pair (e.pair k)))).seq across
  let b := (n.pair (data.pair (u.pair (f.pair i)))).seq across
  i.pair (a.pair b)

def itinerary : Code ℝ (fun x : (ℕ × ℕ) × Crossing × Ports =>
    Opening.itinerary x.1.1 x.1.2 x.2.1 x.2.2) :=
  let v := arg.snd.fst
  let b := v.snd.snd
  let ends := arg.fst.fst.pair (b.pair arg.fst.snd)
  let l := (ends.pair (v.snd.fst.pair arg.snd.snd)).seq Search.P.plan
  v.fst.pair (b.pair l)

def draft : Code ℝ (fun x : PlanIn =>
    Opening.draft x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst.fst.fst
  let data := arg.fst.fst.snd.fst
  let B := arg.fst.snd.fst.fst.snd
  let z := arg.fst.snd.snd
  let q := (n.pair (B.snd.fst.pair z)).seq Alarm.P.label
  let e := q.fst.binary (atom .zeroI) .getD
  let f := q.snd.binary (atom .zeroI) .getD
  let input := n.pair (data.pair (B.fst.fst.pair arg.snd.snd))
  let r := (input.pair (z.pair (e.pair f))).seq crossings
  ((e.pair f).pair (r.pair arg.snd.fst)).seq itinerary

theorem across_time (n : ℕ) (file : Files) (t : Atlas) (e j : ℕ) :
    across.time (n,file,t,e,j) ≤ 810*square n := by
  have := Search.P.load_time n file e
  have := Owner.P.side_time n t (Search.load n file e).1 (Search.load n file e).2.1 j
  have := square_le n
  unfold across; scalar_time; unfold square at *; omega

theorem crossings_time (n : ℕ) (file : Files) (t t' : Atlas) (z e f : ℕ) :
    crossings.time ((n,file,t,t'),z,e,f) ≤ 4300*square n := by
  have := across_time n file t e z
  have := across_time n file t f z
  have := across_time n file t' e (Opening.across n file t e z)
  have := across_time n file t' f (Opening.across n file t f z)
  have := square_pos n
  unfold crossings; scalar_time; omega

theorem itinerary_time (e f : ℕ) (x : Crossing) (p : Ports) :
    itinerary.time ((e,f),x,p) ≤ 620*p.length+900 := by
  have := Search.P.plan_time e x.2.2 f x.2.1 p
  unfold itinerary; scalar_time; omega

theorem itinerary_length (e f : ℕ) (x : Crossing) (p : Ports) :
    (Opening.itinerary e f x p).2.2.length ≤ p.length+1 := by
  have := side_bound x.2.1 x.2.2 p
  simp only [Opening.itinerary,Search.P.arrange,Search.strandLabels,List.length_append,
    Search.P.weave_length,List.length_cons,List.length_nil]
  omega

theorem draft_time (E : Context) (X : State) (z : ℕ) (p : Ports) (t : Atlas) :
    draft.time ((E,X,z),p,t) ≤ 620*p.length+6500*square E.1.1 := by
  let e := (label E.1.1 X.1.2.2.1 z).1.getD 0
  let f := (label E.1.1 X.1.2.2.1 z).2.getD 0
  have := Alarm.P.label_time E.1.1 X.1.2.2.1 z
  have := crossings_time E.1.1 E.2.1 X.1.2.1.1 t z e f
  have := itinerary_time e f (Opening.crossings E.1.1 E.2.1 X.1.2.1.1 t z e f) p
  have := square_le E.1.1
  unfold draft; scalar_time; unfold e f at *; omega

theorem draft_length (E : Context) (X : State) (z : ℕ) (p : Ports) (t : Atlas) :
    (Opening.draft E X z p t).2.2.length ≤ p.length+1 := itinerary_length ..

end
end GM.Opening.P

