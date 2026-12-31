import Rank2.UniformForest.Fragments
import Rank2.Online.Branch

/-! Bind calls the generator of the chosen continuation exactly once
and propagates a failure without inspecting any alternative labels.
Branch selection takes thunks to avoid constructing the unvisited arm. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


namespace FF'

@[macro_inline] def bind (e : FF' p view c b)
    (k : ∀ z, FF' (q (view z)) next c b') :
    FF' (p.bind q) next c (b+b'+1) where
  run h x := chain (e.run h x) fun
    | none => .pure none
    | some ⟨z,v⟩ => (k z).run h v
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv hp hw =>
      simp only [chain,hv,Run.pure,Nat.add_zero,Nat.max_zero]
      exact .fail rfl (hp.failure q) ((hw.charge (show 16 ≤ 16384 by decide)).mono
        le_rfl (by omega))
    | @send w z v a hv hp hr hw =>
      simp only [chain,hv]
      cases (k z).ok h hr with
      | fail ht hq hh => exact .fail ht (hp.bind hq) (hw.join hh)
      | send ht hq hs hh => exact .send ht (hp.bind hq) (hs.mono (by omega)) (hw.join hh)
  same := by
    intro K _ _ h g x
    apply (e.same h g x).chain
    rintro (_|⟨z,v⟩)
    · exact ⟨rfl,rfl⟩
    exact (k z).same h g v

theorem tested {f : Flow A V} {r : Code A Flag}
    {u : Run Bool} {v : Run (Reply V view K)}
    (h₁ : Sim N c b Flag u (r.run h a))
    (h₂ : Played N c b' h (if (r.run h a).val then p else f) a view v)
    (hc : b+b'+1 ≤ c) :
    Played N c 0 h (Flow.branch r p f) a view
      ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩ := by
  cases h₂ with
  | @fail w ht hp hw =>
    refine .fail ht (w:=(r.run h a).work+1+w) ?_ ?_
    · simp only [h₁.peak]
      exact Trace.branch r hp
    rw [Nat.add_assoc]
    exact h₁.paid.branch hw hc
  | @send w _ _ y ht hp hr hw =>
    refine .send ht (y:=y) (w:=(r.run h a).work+1+w) ?_ ?_ ?_
    · simp only [h₁.peak]
      exact Trace.branch r hp
    · exact hr.mono (by omega)
    rw [Nat.add_assoc]
    exact h₁.paid.branch hw hc

@[macro_inline] def branch {r : Code A Flag} {f : Flow A V}
    (e : EC r c t) (u : Unit → FF' p view c b) (v : Unit → FF' f view c b')
    (hc : t+max b b'+1 ≤ c := by decide) :
    FF' (Flow.branch r p f) view c 0 where
  run h x := Online.branch (e.run h x)
    (fun _ => (u ()).run h x) (fun _ => (v ()).run h x)
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    simp only [Online.branch,chain,ht.rep.addr]
    refine tested ht ?_ hc
    split
    · exact ((u ()).ok h hx).mono le_rfl (le_max_left ..)
    exact ((v ()).ok h hx).mono le_rfl (le_max_right ..)
  same := fun h g x => (e.same h g x).branch ((u ()).same h g x) ((v ()).same h g x)

end FF'
end Rank2.Online
