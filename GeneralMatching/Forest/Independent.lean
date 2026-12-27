import GeneralMatching.Forest.Strand
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
記録グラフの独立性の双対表示。任意の辺値を端点値の和で補間できること。
ここで使う次元と線形写像は検査の証明用で、実行時には作らない。
-/
namespace GM
open Finset
noncomputable section

def Within (g : Ends) (V E : Nodes) := ∀ e ∈ E, g.a e ∈ V ∧ g.b e ∈ V

def Loopless (g : Ends) (E : Nodes) := ∀ e ∈ E, g.out e

def Represent (g : Ends) (E : Nodes) (w : ℕ → ℝ) :=
  ∃ p : ℕ → ℝ, ∀ e ∈ E, p (g.a e)+p (g.b e) = w e

def Independent (g : Ends) (E : Nodes) := ∀ w, Represent g E w

def Rigid (g : Ends) (V E : Nodes) :=
  ∀ p : ℕ → ℝ, (∀ e ∈ E, p (g.a e)+p (g.b e) = 0) → ∀ v ∈ V, p v = 0

variable {g : Ends} {V E H : Nodes} {l : Ports} {i j e : ℕ}

theorem Independent.sub (h : Independent g E) (le : H ⊆ E) : Independent g H := by
  intro w
  obtain ⟨p,hp⟩ := h w
  exact ⟨p,fun e he => hp e (le he)⟩

namespace Within

def unbox (S : Nodes) (z : ↥S → ℝ) (i : ℕ) :=
  if hi : i ∈ S then z ⟨i,hi⟩ else 0

@[simp] theorem unbox_mem (z : ↥V → ℝ) (hi : i ∈ V) : unbox V z i = z ⟨i,hi⟩ :=
  dif_pos hi

def linear (h : Within g V E) : (↥V → ℝ) →ₗ[ℝ] (↥E → ℝ) where
  toFun z e := z ⟨g.a e,(h e e.property).1⟩ + z ⟨g.b e,(h e e.property).2⟩
  map_add' := by intro x y; ext e; simp only [Pi.add_apply]; abel
  map_smul' := by intro c x; ext e; simp [mul_add]

theorem surj (h : Within g V E) : Function.Surjective h.linear ↔ Independent g E := by
  constructor
  · intro hs w
    obtain ⟨z,hz⟩ := hs (fun e => w e)
    refine ⟨unbox V z, fun e he => ?_⟩
    rw [unbox_mem _ (h e he).1,unbox_mem _ (h e he).2]
    exact congrFun hz ⟨e,he⟩
  · intro h' w
    obtain ⟨p,hp⟩ := h' (unbox E w)
    refine ⟨fun v => p v,funext (fun e => ?_)⟩
    exact (hp e e.property).trans (unbox_mem _ e.property)

theorem inj (h : Within g V E) : Function.Injective h.linear ↔ Rigid g V E := by
  constructor
  · intro hi p hp v hv
    have eq : h.linear (fun i => p i) = h.linear 0 := by
      rw [map_zero]; exact funext fun e => hp _ e.property
    exact congrFun (hi eq) ⟨v,hv⟩
  · intro hr p q hq
    refine funext (fun v => sub_eq_zero.mp ?_)
    have t := hr (unbox V (p-q)) (by
      intro e he
      rw [unbox_mem _ (h e he).1,unbox_mem _ (h e he).2]
      change h.linear (p-q) ⟨e,he⟩ = 0
      rw [map_sub,hq,sub_self]; rfl) v v.property
    rw [unbox_mem _ v.property] at t
    exact t

theorem square (h : Within g V E) (eq : E.card = V.card) :
    Rigid g V E ↔ Independent g E := by
  rw [← h.surj,← h.inj]
  apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  simp [eq]

end Within

theorem Independent.card (h : Independent g E) (w : Within g V E) : E.card ≤ V.card := by
  have t := w.linear.finrank_range_le
  rw [LinearMap.range_eq_top.mpr (w.surj.mpr h),finrank_top] at t
  simpa using t

theorem Strand.jump (h : Strand g.joins i l j) (p : ℕ → ℝ)
    (hz : ∀ e ∈ ids l, p (g.a e)+p (g.b e) = 0) :
    p j = if l.length % 2 = 0 then p i else -p i := by
  induction h with
  | nil => rfl
  | @cons a d b j l r t ih =>
    have z := hz d List.mem_cons_self
    rw [r.eval] at z
    rw [ih (fun e he => hz e (List.mem_cons_of_mem _ he)),List.length_cons]
    split <;> split <;> first | omega | linarith

namespace Ring

theorem within (h : Ring g.joins V l) : Within g V (ids l).toFinset := by
  intro e he
  obtain ⟨a,ha,b,hb,_,r⟩ := h.link (List.mem_toFinset.mp he)
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩

theorem rigid (h : Ring g.joins V l) : Rigid g V (ids l).toFinset := by
  intro p hp v hv
  obtain ⟨e,k,r,t⟩ := h.point hv
  obtain ⟨a,hs⟩ := r.closed
  obtain ⟨eq,_⟩ := hs.head
  subst a
  have z := hs.jump p (fun e he => hp _ (List.mem_toFinset.mpr ((t.map Prod.snd).symm.subset he)))
  rw [r.odd,if_neg (by decide : ¬(1:ℕ) = 0)] at z
  linarith

theorem independent (h : Ring g.joins V l) : Independent g (ids l).toFinset :=
  (h.within.square h.edges).mp h.rigid

end Ring
end
end GM
