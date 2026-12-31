import Rank2.Online.Skip

/-! Source lower bounds can be composed without inspecting the terminal
continuation. For every finite wire shape, an online evaluator implies
that the source really reaches its continuation. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {K I J α β : Type} {A B C W : Wire} {m n u c : ℕ}

class Packable (A : Wire) : Prop where
  exists_rep : ∀ {K : Type} (y : A K), ∃ (n : ℕ) (x : Storage A K), Rep n A x y

namespace Packable

instance : Packable Scalar := ⟨fun y => ⟨0,y,rfl⟩⟩
instance (I : Type) : Packable (Addr I) := ⟨fun y => ⟨0,y,rfl⟩⟩

instance [Packable A] [Packable B] : Packable (Both A B) where
  exists_rep := by
    intro K v
    obtain ⟨n,x,hx⟩ := exists_rep (A:=A) v.1
    obtain ⟨m,y,hy⟩ := exists_rep (A:=B) v.2
    exact ⟨max n m,(x,y), (hx.mono (le_max_left ..)).pair (hy.mono (le_max_right ..))⟩

instance [Fintype I] [Address I] [Listing I] [Packable A] : Packable (Table I A) where
  exists_rep := by
    intro K v
    choose n x hx using fun i => exists_rep (A:=A) (v i)
    let f := fun i => Run.pure (x i)
    let m := max (Fintype.card I) (Finset.univ.sup n)
    refine ⟨m,(Listing.collect f).val,(Listing.depth f).trans
      (limit_mono (le_max_left ..)),fun i => ?_⟩
    rw [Listing.read]
    exact (hx i).mono (le_max_of_le_right (Finset.le_sup (f:=n) (Finset.mem_univ i)))

end Packable

variable {p : Flow A B α} {view : I → α}

theorem EF'.toll [Packable A] (e : EF' p view c u)
    (hp : AtLeast p.finish n) : Toll p n := by
  intro K _ _ h y D W z k t hk
  obtain ⟨b,x,hx⟩ := Packable.exists_rep (A:=A) y
  obtain ⟨s,w,ht,_,_⟩ := e.ok h hx
  have hn := hp h y
  rw [ht.finish] at hn
  rw [ht z k]
  exact Nat.add_le_add hn (hk _ _)

theorem EF'.passes [Packable A] (e : EF' p view c u) : Toll p 0 :=
  e.toll (AtLeast.none _)

namespace Toll
theorem keep (hp : Toll p n) : Toll p.keep n := by
  intro K _ _ h x D W z k t hk
  have ht := hp h x (W:=Both W A) (z,x)
    (fun i => Code.seq (.pair (.seq .fst .fst) (.pair (.seq .fst .snd) .snd)) (k i))
    (t:=t) (fun i y => by
      simp only [Code.run,Run.bind,Run.pure,Nat.zero_add]
      exact hk i (x,y))
  simpa only [Flow.keep,Code.run,Run.bind,Run.pure,Nat.zero_add] using ht

theorem ignoreOutput (hp : Toll p n) : Toll p.ignoreOutput n :=
  Toll.bind hp.keep (fun _ => Toll.exec _ (AtLeast.none _))

theorem runOn {r : Code W A} (hp : Toll p n) (hr : AtLeast r m) :
    Toll (p.runOn r) (m+n) :=
  Toll.ignoreOutput (Toll.bind (Toll.exec () hr) (fun _ => hp))

end Toll
end Rank2.Online
