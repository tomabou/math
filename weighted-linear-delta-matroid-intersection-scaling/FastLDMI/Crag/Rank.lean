import FastLDMI.Crag.Mapped

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}


theorem impose (h : Useful (fun _ => True) act Z) (l : List K) (p : l.length = Z.length) :
    ∃ x, Z.map (act x) = l := by
  induction Z using List.reverseRecOn generalizing l with
  | nil =>
    simp only [List.length_nil,List.length_eq_zero_iff] at p
    exact ⟨0,p.symm⟩
  | append_singleton Z e ih =>
    cases l using List.reverseRecOn with
    | nil => simp at p
    | append_singleton l b =>
      simp only [List.length_append,List.length_singleton,add_left_inj] at p
      have j : Useful (fun _ => True) act Z := fun P x R q =>
        h P x (R ++ [e]) (by simp [q])
      obtain ⟨x,n⟩ := ih j l p
      obtain ⟨y,_,t,v⟩ := h Z e [] rfl
      let a := (b-act x e)/act y e
      have q (u : Ink U V K) : act (x+a • y) u = act x u + a * act y u := by
        rw [act,add_dotProduct,smul_dotProduct];rfl
      refine ⟨x+a • y,?_⟩
      rw [List.map_append,List.map_singleton,q e,show a * act y e = b-act x e from
        div_mul_cancel₀ _ v,add_comm (act x e) _,sub_add_cancel,←n]
      exact congrArg (· ++ [b]) (List.map_congr_left fun j m => by rw [q,t _ m,mul_zero,add_zero])

def transform (Z : List (Ink U V K)) : (U → K) →ₗ[K] (Fin Z.length → K) where
  toFun x i := act x (Z.get i)
  map_add' x y := by funext i;exact add_dotProduct _ _ _
  map_smul' a x := by funext i;exact smul_dotProduct _ _ _

theorem onto (h : Useful (fun _ => True) act Z) : Function.Surjective (transform Z) := by
  intro y
  obtain ⟨x,v⟩ := impose h (List.ofFn y) (by simp)
  refine ⟨x,List.ofFn_injective ?_⟩
  change List.ofFn (act x ∘ Z.get) = _
  rw [←List.map_ofFn,List.ofFn_get,v]

theorem length_le (h : Useful (fun _ => True) act Z) : Z.length ≤ Fintype.card U := by
  have w := (transform Z).finrank_range_le
  rw [LinearMap.range_eq_top.mpr (onto h),finrank_top,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_fin] at w
  exact w


end
end FastLDMI.Crag
