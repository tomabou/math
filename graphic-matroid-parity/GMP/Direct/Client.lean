import GMP.Direct.Plan

/-! # From a fully owned near service to one of the two late procedures -/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack

variable {start : Setup W V} {K : ℝ}

attribute [local irreducible] Capped.params Capped.cap Shelf.policy Shelf.epsilon
attribute [local irreducible] FrozenChart.charts Shelf.static

theorem compiled {p e f : ℕ} (sh : Budget.Shape n m k)
    (small : p ≤ d*(m*Time.width n)) :
    p + e + 1 + f ≤ (d+1)*(m*Time.width n)+(e+f) := by
  have := sh.charged
  have := sh.pairs
  rw [Nat.succ_mul]
  omega

theorem client (flag : mode.thick = true) (read : Shelf.WordLaw prep ask c)
    (supply : ∀ d₀ a₀, ∃ j K, 0 ≤ K ∧ Supplied mode D start ask A c d₀ a₀ j K) :
    Shelf.Conditional mode := by
  obtain ⟨d₀,prepare⟩ := FrozenChart.preparation_price c
  obtain ⟨a₀,fixed⟩ := Commit.routeCode.bounded
  obtain ⟨j,K,nn,client⟩ := supply d₀ a₀
  obtain ⟨d₁,gen⟩ := Plugs.generation
  apply Shelf.Charged.client (v := mode) (D := Room.service (Shelf.Prepared W) D)
    (setup := (Shelf.install prep Shelf.translate).pipe start)
    (p := Commit.ordinaryTrial (Room.service (Shelf.Prepared W) D) (Room.reader ask A))
    (c := j) (K := ((Shelf.setupRate c d₁+1:ℕ):ℝ)+K) (by positivity)
  intro n m k G s t a sh pos hs range h line named L lib
  rw [flag]
  obtain ⟨w,v,U,cert,stored,first,paid⟩ :=
    Shelf.install_spec (build:=Shelf.translate) (P:= Plugs.Materialized) read gen sh named lib
      (Shelf.policy n k) true
  obtain ⟨N,d,opened,le,probe,offers,invoice⟩ :=
    client sh pos hs range h line named L lib w v U cert stored
  obtain ⟨rot,ord⟩ := cert.first
  have ready := prepare lib h.chart ord cert.extracts
  let z := N.install ready le probe lib a₀ fixed
  refine ⟨z,.inl ⟨rfl,N.installed ready le probe lib a₀ fixed offers⟩,?_⟩
  simp only [Routine.pipe_val,Routine.pipe_cost,first]
  obtain ⟨same,valid⟩ := opened
  refine ⟨⟨?_,valid⟩,invoice.increase ?_⟩
  · unfold Delta.opening at same
    rw [same,Shelf.static]
    exact ⟨rfl,rfl⟩
  exact compiled sh paid

end GMP.Direct
