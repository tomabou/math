import LDMI.Tags
import LDMI.MatrixCode

/-! Masks for a search region. Maximal cuts are tested by two scans.
Each union over the family of bags processes individual memberships. -/
open Finset
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def auxiliary : Prog m 2 450
    (fun x : Frame V × Finset V => x.1.aux x.2) := by
  let z := arg m (Frame V × Finset V)
  exact (z.snd.union v (z.snd.image v v z.fst.mate)).fit _ _

def live : Prog m 2 900
    (fun x : Frame V × Finset V × Finset V => x.1.live x.2.1 x.2.2) := by
  let z := arg m (Frame V × Finset V × Finset V)
  let J := (z.fst.pair z.snd.fst).seq (auxiliary v)
  exact ((z.fst.real.union v J).union v z.snd.snd).fit _ _

def group : Prog m 2 600 (fun x : Dual V W × Finset V => x.1.group x.2) := by
  let Γ := Dual V W × Finset V
  let e := arg m (Γ × V)
  let bags := ((e.fst.fst.inside.get v e.snd).insert v e.snd).tab v
  exact ((arg m Γ).snd.biUnion v v bags).fit _ _

def labels : Prog m 1 300
    (fun x : Site V × State V K W => x.1.labels x.2) := by
  let Γ := Site V × State V K W
  let z := arg m Γ
  let e := arg m (Γ × V)
  let d := e.fst.snd.dual
  exact (z.fst.splitSite z.snd.dual.cuts (d.cuts.inter v (d.inside.get v e.snd))).fit _ _

def sky : Prog m 1 300
    (fun x : Site V × State V K W => x.1.sky x.2) := by
  let Γ := Site V × State V K W
  let z := arg m Γ
  let e := arg m ((Γ × V) × V)
  let i := e.fst.snd
  let test := (i.eqI v e.snd).or (i.mem v (e.fst.fst.snd.dual.inside.get v e.snd))
  let flag := test.congr (t := fun y => y.1.2 ∈ y.1.1.2.d.bag y.2)
    (fun _ => by simp only [Dual.mem_bag])
  let q := flag.filter v (ctx m Γ V).snd.dual.cuts
  exact (z.fst.splitSite (Prog.empty v _) q).fit _ _

def topCuts : Prog m 2 400 (fun x : Dual V W × Finset V => x.1.top x.2) := by
  let Γ := Dual V W × Finset V
  let e := arg m ((Γ × V) × V)
  let cond := (e.snd.mem v e.fst.fst.snd).imp
    (e.fst.snd.mem v (e.fst.fst.fst.inside.get v e.snd)).neg
  let good := ((last m Γ V).mem v (ctx m Γ V).snd).and (cond.all v)
  exact (good.mask v (S := fun x => x.1.top x.2) (fun _ _ => by simp only [Dual.mem_top])).fit _ _

def top : Prog m 2 800 (fun x : Site V × State V K W => x.1.top x.2) := by
  let z := arg m (Site V × State V K W)
  exact ((z.snd.dual.pair (labels v)).seq (topCuts v)).fit _ _

abbrev Place (V K W : Type) := Site V × State V K W × Frame V

def roots : Prog m 1 200 (fun x : Place V K W => x.1.roots x.2.1 x.2.2) := by
  let z := arg m (Place V K W)
  let e := arg m (Place V K W × V)
  exact (z.fst.splitSite z.snd.fst.S ((e.fst.snd.snd.mate.get v e.snd).single v)).fit _ _

def localReal : Prog m 1 300 (fun x : Place V K W => x.1.real x.2.1 x.2.2) := by
  let z := arg m (Place V K W)
  let e := arg m (Place V K W × V)
  let h := e.fst.snd.fst.dual.inside.get v e.snd
  exact (z.fst.splitSite z.snd.snd.real (e.fst.snd.snd.real.inter v h)).fit _ _

def room : Prog m 2 1200 (fun x : Place V K W => x.1.room x.2.1 x.2.2) := by
  let z := arg m (Place V K W)
  let e := arg m (Place V K W × V)
  let r := z.snd.fst
  let world := (z.snd.snd.pair (r.dual.cuts.pair r.S)).seq (live v)
  exact (z.fst.splitSite world (e.fst.snd.fst.dual.inside.get v e.snd)).fit _ _

def bare : Prog m 2 2100 (fun x : Place V K W => x.1.bare x.2.1 x.2.2) := by
  let z := arg m (Place V K W)
  let J := (z.fst.pair z.snd.fst).seq (top v)
  let U := (z.snd.fst.dual.pair J).seq (group v)
  exact ((localReal v).diff v U).fit _ _

def trim : Prog m 2 1400
    (fun x : Dual V W × Frame V × Finset V => x.1.trim x.2.1 x.2.2) := by
  let Γ := Dual V W × Frame V × Finset V
  let z := arg m Γ
  let deleted := (z.snd.fst.pair (z.fst.cuts.diff v z.snd.snd)).seq (auxiliary v)
  let e := arg m ((Γ × Finset V) × V)
  let rows := ((e.fst.fst.fst.inside.get v e.snd).diff v e.fst.snd).tab v
  exact (mkDual z.snd.snd (deleted.put rows) z.fst.q z.fst.price).fit _ _

def expand : Prog m 2 3500
    (fun x : State V K W × Frame V × V => x.1.expand x.2.1 x.2.2) := by
  let z := arg m (State V K W × Frame V × V)
  let r := z.fst
  let f := z.snd.fst
  let b := z.snd.snd
  let d := (r.dual.pair (f.pair (r.dual.cuts.erase v b))).seq (trim v)
  let A := (r.matrix.pair (b.pair (f.mate.get v b))).seq (pivot2 v)
  exact (mkState r.F r.S d A).fit _ _

end LDMI.Compile
