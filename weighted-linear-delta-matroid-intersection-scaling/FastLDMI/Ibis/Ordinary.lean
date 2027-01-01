import FastLDMI.Ibis.Correct

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}


namespace Labels
include b

theorem ordinary (m : i ∉ J) : ∃ e ∈ Z, e.name = some i ∧ tag e = i := by
  obtain ⟨e,v,p⟩ := (b.outside i).mp m
  exact ⟨e,v,p,b.preserve _ v _ p⟩

theorem special (u : Z = P ++ e :: R) (z : e.name = some i) : i ∉ J :=
  (b.outside _).mpr (occurs.mk u z)

theorem prev_ne (u : Z = P ++ e :: R) (m : z ∈ P) : tag z ≠ tag e := by
  intro a
  exact (name (b:=b) u).1 (a ▸ List.mem_map_of_mem m)

end Labels

namespace Rules
include g₀ τ

theorem ordered (m : i ∉ J) (n : j ∉ J)
    (e : height (L.entries.map tag) i < height (L.entries.map tag) j) :
    S.height i < S.height j := by
  obtain ⟨v,t,r,h₁⟩ := Labels.ordinary (b:=τ) m
  obtain ⟨z,u,q',h₂⟩ := Labels.ordinary (b:=τ) n
  obtain ⟨P,R,g⟩ := List.mem_iff_append.mp t
  rw [← h₁,← h₂] at e
  obtain ⟨A,D,s⟩ := List.mem_iff_append.mp ((Labels.higher (b:=τ) g u).mp e)
  have w : L.entries = A ++ z :: (D ++ v :: R) := by rw [g,s];simp
  exact g₀.order _ _ _ w _ q' _ (occurs.mk rfl r)

theorem stable (m : i ∉ J) (n : j ∉ J) :
    height (L.entries.map tag) i < height (L.entries.map tag) j ↔ S.height i < S.height j := by
  refine ⟨ordered (g₀:=g₀) (τ:=τ) m n,fun e => ?_⟩
  have a := (τ.full i).mpr (g₀.named i ((τ.outside _).mp m)).2.2.1
  have v := (τ.full j).mpr (g₀.named j ((τ.outside _).mp n)).2.2.1
  rcases lt_trichotomy (height (L.entries.map tag) i) (height (L.entries.map tag) j) with t|t|t
  · exact t
  · exact (e.ne (congrArg S.height (different a v t))).elim
  exact (lt_asymm e (ordered (g₀:=g₀) (τ:=τ) n m t)).elim

theorem depends {a : U → K} (s : ∀ i, i ∉ J → a i = 0) (r : ∀ i ∈ J, x i = y i) :
    x ⬝ᵥ a = y ⬝ᵥ a := by
  apply sum_congr rfl
  intro i _
  by_cases n : i ∈ J
  · rw [r _ n]
  simp [s i n]

theorem cash (r : ∀ i ∈ J, x i = y i) : L.cash x = L.cash y := by
  funext n;exact depends (g₀:=g₀) (τ:=τ) (a:=L.roots n)
    (fun _ m => g₀.free _ ((τ.outside _).mp m) _) r

theorem same (v : e ∈ special L.entries) (r : ∀ i ∈ J, x i = y i) :
    act x e = act y e :=
  depends (g₀:=g₀) (τ:=τ) (a:=e.vec) (fun _ m => g₀.hides _ ((τ.outside _).mp m) e v) r

end Rules

end
end FastLDMI.Ibis
