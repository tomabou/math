import GMP.Time.Search.WireSingle

/-!
# A conditional outlet with a scalar flag for marked pieces
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {q : Ink} {x : ℕ} {r w : Bool} {m : Canopy.Store}

abbrev Board := (ℕ × ℕ) × Bool × Sink
abbrev Switch := (Board × Bool) × Info

def send (z : Board × ℕ) :=
  let u := z.1
  Cost.bind (gate (u.1,u.2.1,u.2.2.2.1,z.2)) fun v => deliver (v,u.2.2.1)

def switch (z : Switch) :=
  Cost.branch (ret z.2.1.1) (fun _ => send (z.1.1,z.2.2.1)) fun _ =>
  Cost.branch (Cost.disj z.1.2 z.2.1.2) (fun _ => cleared 0)
    (fun _ => send (z.1.1,z.2.2.2))

theorem send_expr : Expr Bit send := by certify_cost [gate_expr,deliver_expr]
theorem switch_expr : Expr Bit switch := by certify_cost [send_expr,cleared_expr]

def board (a : Site) (i x : ℕ) (w : Bool) (y : Pattern) (q : Ink) : Board :=
  ((a.site,i),w,letter a x y q)

def channel (a : Site) (i x : ℕ) (y : Pattern) (w r : Bool) (q : Ink) :=
  sink x (fun u => (r = true → ¬a.markedAt q i) ∧ a.directOut q y i w u)

theorem send_eq (a : Site) (i x : ℕ) (w : Bool) (y : Pattern) (q : Ink) (z : ℕ) :
    send (board a i x w y q,z) = (arrow (.gate a.site i w y z) (.pole false x),2) := rfl

theorem switch_price (a : Site) (i x : ℕ) (w r : Bool) (y : Pattern) (q : Ink) (g : Info) :
    (switch ((board a i x w y q,r),g)).2 ≤ 5 := by
  cases e : g.1.1 <;> cases f : (r || g.1.2) <;>
    simp [switch,Cost.branch,ret,Cost.disj,send_eq,cleared_eq,e,f]

theorem Options.ordinary_on {g : Info} (h : Options a i q g) (v : g.1.1 = true) :
    Sends (switch ((board a i x w y q,r),g)).1 (channel a i x y w r q) := by
  simp only [switch,Cost.branch,ret,v,ite_true,send_eq,h.ordinary]
  apply Sends.arc
  intro u v
  unfold channel sink Site.directOut Site.picks
  simp [h.clear.mp ‹g.1.1 = true›]

theorem Options.muted {g : Info} (h : Options a i q g) (v : g.1.1 = false)
    (e : (r || g.1.2) = true) :
    Sends (switch ((board a i x w y q,r),g)).1 (channel a i x y w r q) := by
  simp only [switch,Cost.branch,ret,v,Cost.disj,e,Bool.false_eq_true,ite_false,ite_true,cleared_eq]
  apply Sends.mute
  rintro u v0 ⟨⟨s,t,l,_⟩,_⟩
  have j := of_not_not (mt h.clear.mpr (by simp [v]))
  rcases Bool.or_eq_true_iff.mp e with z|z
  · exact s z j
  rcases l with ⟨x,_⟩|⟨_,x,_⟩
  · exact x j
  exact x (h.large.mp z)

theorem Options.extra_on {g : Info} (h : Options a i q g) (v : g.1.1 = false)
    (e : (r || g.1.2) = false) :
    Sends (switch ((board a i x w y q,r),g)).1 (channel a i x y w r q) := by
  simp only [switch,Cost.branch,ret,v,Cost.disj,e,Bool.false_eq_true,ite_false,send_eq,h.special]
  obtain ⟨r,l⟩ := Bool.or_eq_false_iff.mp e
  have j := of_not_not (mt h.clear.mpr (by simp [v]))
  have p := mt h.large.mpr (by simp [l])
  apply Sends.arc
  intro u v
  unfold channel sink Site.directOut Site.picks
  simp [j,p,r]

end GMP.Search.Wire.Print

