import FastLDMI.Weir.Barrier

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Weir
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j : U} {x y : U → K} {g f : V → K} {v : V} {s t d a : Finset V}
    {A X Y : Site V K} {c N b n b' n' : ℕ} {z : Bool} {p : V}
    {C : Context U V K} {L M : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K} {T W : Folio U V K}
    {J : List U} {r : Record U K}

variable {w : Bridge C s f A t z} {j₀ : Tail C f A t a}
    {h : Correct C A L} {k : Correct C (full t f p) M}


namespace Bridge
include w h k

theorem order (q : (weave z a L M).entries = P ++ e :: R) (v : e.name = some i)
    (n : occurs R j) : C.slots.height j < C.slots.height i := by
  rcases Weir.split q with ⟨_,_,_,r,rfl,rfl,rfl⟩|⟨_,r,rfl⟩
  · rcases occurs_append.mp n with n|n
    · exact h.order _ _ _ r _ v _ (found.mp n)
    have t := w.present (h:=h) (occurs.mk r v)
    exact (Bool.false_ne_true ((w.later (k:=k) n).symm.trans t)).elim
  exact k.order _ _ _ r _ v _ n

theorem pass (q : (weave z a L M).entries = P ++ e :: R) (b : e.name = some i)
    (j : Hush (act x) P) (m : v ∈ C.arms)
    (t' : C.slots.height i < C.slots.height (C.project v) ∨
      (v = C.embed i ∧ act x e = 0)) (y : v ∈ d) :
    ¬Won C.hub C.form (full s f p) (C.lift x) d := by
  intro j₁
  have u : Hit C.hub C.form s f (C.lift x) d := j₁
  rcases Weir.split q with ⟨_,_,_,r,rfl,rfl,rfl⟩|⟨_,r,rfl⟩
  · have j₀ := w.yes (w.present (h:=h) (occurs.mk r b)) (w.marks _ m)
    rcases w.cut u with f|⟨l,_⟩
    · exact disjoint_left.mp w.split.disjoint j₀ (f.1.sub y)
    exact h.pass _ _ _ r _ b _ (quiet.mp j) _ m t' _ (mem_inter.mpr ⟨y,j₀⟩) l
  obtain ⟨i₁,i₂⟩ := hush_append.mp j
  exact k.pass _ _ _ r _ b _ i₂ _ m t' d y (w.skip (h.silent _ (quiet.mp i₁)) u)

theorem silent (v : Hush (act x) (weave z a L M).entries) :
    ¬sees C.hub C.form s f (C.lift x) :=
  w.empty (h.silent _ (quiet.mp (hush_append.mp v).1)) (k.silent _ (hush_append.mp v).2)

include j₀
theorem best (q : First (act x) e (weave z a L M).entries) :
    Best C.star C.arms C.hub C.form (full s f p) (C.lift x) e.pick := by
  rcases First.append.mp q with u|⟨u,v⟩
  · obtain ⟨_,rfl,n⟩ := first.mp u
    obtain ⟨_,_,d⟩ := w.trek
    exact w.winner (m₀:=w.crown) (w₀:=d) (h.best _ _ n) j₀
  exact w.before (h.silent _ (quiet.mp u)) (k.best _ _ v)

end Bridge


end
end FastLDMI.Weir
