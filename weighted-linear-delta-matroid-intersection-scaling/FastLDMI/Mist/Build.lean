import FastLDMI.Mist.Shell

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Mist
open Arms Polar Port Gale Coast Star
open Arms.Portal Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

open Wave Reef Atoll
variable {p₀ k₀ : I} {U J : Finset I} {T : List (I × I)}
    {z : Stop V n → Column I K} {b : Stop V n → Bool}
    {W : List (Stop V n × Note I K)} {Z : Footer I K}
    {c : Cell (Stop V n) I K} {o : Order I}
    {u₀ : I → V → K} {x₀ : Column I K}

variable [DecidableEq K]


variable {δ : Finset V} {ρ : I → K} {ξ : Stop V n → K}

variable {r₀ : Panel h q B A p H l r M t m F j₀ v d₀}

variable {u₁ : Shell B A p M v C p₀ k₀}


include r₀ u₁

theorem upper (ρ : I → K) : Ordered (view (symbols C) ρ) := by
  intro i j m
  by_contra u
  by_cases t : i = p₀
  · subst i
    obtain ⟨X,x,k⟩ := u₁.fixed.thin j u
    exact (u₁.early X x _ (Band.mem k)).not_ge m
  by_cases t' : i = k₀
  · subst i;exact u (u₁.gap.2 _)
  obtain ⟨X,r,v⟩ := u₁.total _ t t'
  obtain ⟨P,R,y⟩ := List.append_of_mem r
  obtain ⟨Y,b,k⟩ := u₁.screen.sparse _ _ _ y _ v _ u
  have z : Aligned (P ++ X :: R) := y ▸ r₀.aligned
  exact (z.split.2.2 _ b X (.head _) j (Band.mem k) i v).not_ge m

theorem dock : Dock C (lights C) p₀ k₀ := by
  refine ⟨⟨upper (r₀:=r₀) (u₁:=u₁) 0,subset_univ _,?_,?_⟩,
    hub (r₀:=r₀) (u₁:=u₁),?_,u₁.last⟩
  · intro i b
    rcases (mem_filter.mp b).2 with u|⟨j,y⟩
    · exact .inl u
    apply Or.inr
    change ∃ k ∈ lights C, C.2 i k ≠ 0
    by_cases x : i = p₀
    · subst i
      exact any (r₀:=r₀) (u₁:=u₁) u₁.fixed j y
    by_cases x' : i = k₀
    · subst i;exact (y (u₁.gap.2 _)).elim
    obtain ⟨X,n,a⟩ := u₁.total i x x'
    obtain ⟨P,R,e⟩ := List.append_of_mem n
    obtain ⟨Y,m,w⟩ := u₁.screen.sparse _ _ _ e _ a _ y
    obtain ⟨l,v,g⟩ := light (r₀:=r₀) u₁.screen (e.symm ▸ List.mem_append_left _ m)
    refine ⟨l,g,?_⟩
    rwa [u₁.screen.prior _ _ _ e _ a _ m _ v,←u₁.screen.prior _ _ _ e _ a _ m _ w]
  · intro i _ r
    simp only [lights,mem_filter,mem_univ,true_and,not_or,not_not,not_exists] at r
    exact r
  simp [lights,u₁.gap.1,u₁.gap.2]

theorem build (a : ∀ e, Echo B A.normal M (col F e) (z e)) :
    Diagram B A p M F v C (lights C) p₀ k₀ z :=
  ⟨dock (r₀:=r₀) (u₁:=u₁),space (u₁:=u₁),u₁.hub,u₁.hole,u₁.screen,u₁.fixed,a,
    fun e => new (r₀:=r₀) (u₁:=u₁) (a e)⟩


end
end FastLDMI.Mist
