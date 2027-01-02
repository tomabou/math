import NR53.Bloom

/-! A common numerical update for both sources of a new bud.
Repeated names in the lane need no deletion and are fully charged. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s t : Arena F p r N} {x y z : Vertex p r (N+1)}
  {f : UMP.HI.Fork (Vertex p r (N+1))}
variable {u : Frame F} {g : Guidebook} {d : Step2 (Vertex p r (N+1))}
  {l i : ℕ} {b : ForestData} {v : Vertex p r (N+1)}

def repaint (g : Guidebook) (u : ChartData F) (b : ForestData) (p : Pin) (v : ℕ) :
    ChartData F := ((u.1.1+1,logPin p v u.1.2),modify (g.2.1,b.1) p v u.2.1 (lane (widthOf g) p u.2.2),
      extendLane p u.2.2)

theorem Caption.width (h : Caption J S N g) : widthOf g = span p r N := by
  simp [widthOf,plain,heightOf,stash,h.dims]

theorem history_pool (cap : 2*p ≤ N) (h : workset M N s) : Allotted J S s := by
  obtain ⟨m,tr⟩ := h.1.1.2.2.2
  exact (tr.pool_from_chart (setup_bank cap) off_input
    (fun y hy => (setup_lines.distinct y hy).symm)).2

theorem Displays.lane_bound (q : Displays J S N s u) (cap : 2*p ≤ N)
    (sz : 2*J.card+S.card = r) (h : workset M N s) : (chart u).2.2.1 ≤ 2*r := by
  have a := history_pool cap h
  have lim := (occupied_size _ a.1).trans (allot_rows M sz a)
  exact q.line.size.trans (by omega)

theorem Displays.repaint_ok (q : Displays J S N s u)
    (cap : 2*p ≤ N) (h : workset M N s)
    (whole : ∀ i j, s.block i = s.block j → d.inside i = d.inside j)
    (ok : d.Valid (cfg J S N).base s.A)
    (two : d.Two s.A d.g v) (pay : Pays (cfg J S N) s t l (!d.tipRow))
    (pool : t.pool = d.swap s.pool) (pairs : t.dummy = insert (d.tip,d.bud) s.dummy)
    (num : t.A = d.after s.A) (tag : ∀ z,
      tagged (u.1.2.1,b.1) (pin ident d) (ident z) = d.inside z) :
    let out := repaint u.1 (chart u) b (pin ident d) (ident v)
    out.1.1 = s.used+1 ∧ gridOK ident (d.after s.A) out.2.1 ∧ ShortLane r ident (cfg J S N) t out.2.2 ∧
      Accounts ident t out.1.2 ∧ WideLane ident (cfg J S N) t out.2.2 := by
  obtain ⟨m,tr⟩ := h.1.1.2.2.2
  have out := (tr.outside_pool ((seed (N := N) M).stage (table_support M N))
    (setup_bank cap) off_input (fun y hy => (setup_lines.distinct y hy).symm) whole ok).2.2
  have lim : ∀ i : Vertex p r (N+1), ident i < widthOf u.1 := by
    rw [q.book.width];exact size_id
  exact ⟨congrArg Nat.succ q.used,modify_ok ident_inj q.numeric tag ok two
    (fun z a => q.line.axis lim ok (fun i hi => out i hi.1 hi.2.symm) a),
    q.line.more pay pool ok,q.log.add ident_inj (TipWalls.trace (setup_bank cap) tr)
      (TipPaths.trace (setup_bank cap) tr) whole ok two pairs num,q.wide.more ok pairs⟩

end NR53.Ordinary.HI
