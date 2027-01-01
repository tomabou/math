import FastLDMI.Lagoon.Transfer

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Lagoon
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin
open Global.Finder
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}

variable {U : Type} [Fintype U] [DecidableEq U] {ι : U → V} {π : V → U}
    {price : U → ℤ} {S : Slots U} {i₀ j₁ k₀ p₀ : U} {x₀ y₀ : U → K}
    {c₀ : ℕ → ℤ} {D : List (Jet.Rod U K)} {w₀ : Axis U}

variable {g₀ : Place S price ι π δ l Q} {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}
    {e₀ : ∀ j, Fen.colored price (c₀ j) (Fen.roots ι (Basin.place p v) j)}
    {E : List (Event a n V K)}

open Crag Reef
variable {P₁ R₁ : List (Event a n V K)} {v₁ : Event a n V K}
    {k₁ : Ink U V K} {T₁ : List (Ink U V K)}

variable {pos : page true B A N p W = P₁ ++ u :: R₁}
    {mark : Cay.name π k₀ p₀ W.1 u = some i₀}


include z g₀ a₀ b₀

theorem index (m : u ∈ page true B A N p W) (n₁ : Cay.name π k₀ p₀ W.1 u = some i₀) :
    ι i₀ ∈ l ∧ i₀ ≠ k₀ ∧ i₀ ≠ p₀ ∧ ι i₀ ∈ A.zone ∧
    Atoll.barrier l u = n + l.idxOf (ι i₀) := by
  have e := station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)
  have y := place (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (m₀:=Cay.is_busy.mpr (Cay.marked n₁))
  obtain ⟨P,R,k⟩ := List.mem_iff_append.mp m
  refine ⟨y.1,y.2.1,y.2.2,?_,?_⟩
  · exact z.plan.sub (mem_union_left _ ((z.fielding.mem _).mp y.1).1)
  rw [Atoll.barrier,e.key (pos:=k) (mark:=n₁)]
  rfl

include pos mark

theorem below (m : v₁ ∈ R₁) (x : Cay.name π k₀ p₀ W.1 v₁ = some j₁) :
    S.height j₁ < S.height i₀ := by
  have j := index (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (by rw [pos];simp) mark
  have t := index (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (by rw [pos];simp [m]) x
  have h := (station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)).before (pos:=pos) (mark:=mark) _ m
  rw [t.2.2.2.2] at h
  simpa only [g₀.back] using g₀.sorted _ j.1 _ t.1 (Nat.lt_of_add_lt_add_left h)

theorem early (x₀ : U → K) (m : Hush (act x₀ ∘ ink ι π k₀ p₀ p v F j₀ u₀ W) P₁)
    (y : V) (j : y ∈ l) (b : S.height i₀ < S.height (π y) ∨
      (y = ι i₀ ∧ act x₀ (ink ι π k₀ p₀ p v F j₀ u₀ W u) = 0)) :
    ∀ s, y ∈ s → ¬Won h B A (Fen.fill δ π x₀) s := by
  have e := station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)
  have t := index (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) (by rw [pos];simp) mark
  have r := normal (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀) k₀ p₀ x₀
  have l₁ := (r.initial pos).mpr m
  rcases first_or (sig p v F (Fen.fill δ π x₀)) (u::R₁) with l₂|⟨v₁,f⟩
  · have k := z.relay.silent (z.image d) (Fen.clean δ π x₀)
      (by rw [show Reef.all _ _ _ _ = _ from pos];exact hush_append.mpr ⟨l₁,l₂⟩)
    exact fun s _ q => k ⟨s,q.1.sub,q.1.legal,q.2⟩
  have a₁ : First (sig p v F (Fen.fill δ π x₀)) v₁ (page true B A N p W) := by
    rw [pos];exact First.append.mpr (.inr ⟨l₁,f⟩)
  apply (z.relay.first (z.image d) (Fen.clean _ _ _) a₁ (standardOrder (a+2))).2 y j
  have g : n+l.idxOf (ι i₀) ≤ Atoll.barrier l v₁ := by
    rcases List.mem_cons.mp f.mem with rfl|w
    · exact t.2.2.2.2.symm.le
    exact ((station (z:=z) (g₀:=g₀) (a₀:=a₀) (b₀:=b₀)).before (pos:=pos) (mark:=mark) _ w).le
  rcases b with b|⟨rfl,b⟩
  · refine lt_of_lt_of_le (Nat.add_lt_add_left ?_ n) g
    by_contra! w
    rcases w.eq_or_lt with w|w
    · have m' : ι i₀ = y := (List.idxOf_inj t.1).mp w
      rw [← m',g₀.back] at b;exact lt_irrefl _ b
    have z' := g₀.sorted _ t.1 _ j w
    rw [g₀.back] at z';exact (not_lt.mpr z'.le) b
  rcases List.mem_cons.mp f.mem with v|w
  · subst v₁
    exact (f.ne ((r _ _ _ pos l₁).mpr b)).elim
  exact e.before (pos:=pos) (mark:=mark) _ w


end
end FastLDMI.Lagoon
