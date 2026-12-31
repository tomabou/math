import Rank2.Internal.PulsePermute

/-! In a prime graph, every triangle at a nonuniversal center is controlled
by at least one nonneighbor. This covers complete neighborhoods too. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}
variable {r : Fin m → K} {v : K}

theorem cross (hp : Naji.Prime (Edge W))
    (h : Closed W k) (e : Edge W i k) : ∃ j, Edge W j i ∧ Far W k j := by
  by_contra ht
  apply hp.twin (hp.ne e)
  intro j hji hjk
  refine ⟨fun he he' => ht ⟨j,hp.symm he,hjk.symm,he'⟩,?_⟩
  intro he
  exact h e (hp.symm he) hji.symm

theorem get_open (hp : Naji.Prime (Edge W)) (h : Closed W k)
    (e : Edge W i k) : Open W i := by
  obtain ⟨j,f,hn⟩ := cross hp h e
  exact ⟨k,j,hp.symm e,f,hn⟩

theorem distinguish (hp : Naji.Prime (Edge W)) (h : Closed W k)
    (e : Edge W i k) (f : Edge W j k) (g : Edge W i j) :
    (∃ l, Edge W i l ∧ Far W j l ∧ Far W k l) ∨
    (∃ l, Edge W j l ∧ Far W i l ∧ Far W k l) := by
  by_contra hh
  apply hp.twin (hp.ne g)
  intro l hli hlj
  constructor
  · intro t hn
    have hlk : k ≠ l := fun eq => f (by rw [eq]; exact hn)
    have he : H W k l = 0 := by by_contra a; exact h f (hp.symm a) hlj.symm hn
    exact hh (.inl ⟨l,t,⟨hlj.symm,hn⟩,hlk,he⟩)
  intro t hn
  have hlk : k ≠ l := fun eq => e (by rw [eq]; exact hn)
  have he : H W k l = 0 := by by_contra a; exact h e (hp.symm a) hli.symm hn
  exact hh (.inr ⟨l,t,⟨hli.symm,hn⟩,hlk,he⟩)

theorem closed_id (hw : Silent W (Support.all m)) (hf : Full W)
    (hp : Naji.Prime (Edge W)) (h : Closed W k) (e : Edge W i k) (f : Edge W j k)
    (g : Edge W i j) : ∃ l, Far W k l ∧ Id W i j k l := by
  rcases distinguish hp h e f g with ⟨l,t,a,b⟩|⟨l,t,a,b⟩
  · have hh := get_id hw hf hp (get_open hp h f) g (hp.symm f) e a
    exact ⟨l,b,hh.swap hw hf g e f t b a⟩
  have hh := get_id hw hf hp (get_open hp h e) (hp.symm g) (hp.symm e) f a
  exact ⟨l,b,(hh.swap hw hf (hp.symm g) f e t b a).reverse hw.standard (hp.symm g) f e⟩

theorem triangle (hw : Silent W (Support.all m)) (hf : Full W)
    (hp : Naji.Prime (Edge W)) (hn : ¬ Cut.Whole W k)
    (e : Edge W i k) (f : Edge W j k) (g : Edge W i j) :
    ∃ l, Far W k l ∧ Id W i j k l := by
  by_cases h : Open W k
  · unfold Cut.Whole at hn
    push Not at hn
    obtain ⟨l,hl,he⟩ := hn
    have ht : Far W k l := ⟨hl.symm,hw.standard.noEdge he⟩
    exact ⟨l,ht,get_id hw hf hp h e f g ht⟩
  exact closed_id hw hf hp (not_open h) e f g

end Rank2.Internal.Pulse
