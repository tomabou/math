import FastLDMI.Global.Strip.Total

/-! # Propagation of physical pivot payments through represented nodes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Payout
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

open Finder.Pressure Finder.Shadow
variable {α θ : Wave W}

def Burst (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (P : Input V K) (D : Finset V) (A : Node V K) (α : Wave W) :=
  ∃ X L, Held c₀ R₀ F₀ A X ∧ Vault.Valid P A L ∧
    Signal.Leads P (inside A.scope) A.hub A.rates L X D c₀.d.owner α

def touched (D C : Finset V) := Signal.Active (inside C) D

theorem touched_iff : touched D C ↔ 0 < portion D C := by
  rw [portion,card_pos]
  exact ⟨fun ⟨i,x,y⟩ => ⟨i,mem_inter.mpr ⟨y,x⟩⟩,fun ⟨i,p⟩ =>
    ⟨i,(mem_inter.mp p).2,(mem_inter.mp p).1⟩⟩

theorem used (D C : Finset V) : Signal.used D (inside C) = portion D C := by
  classical
  unfold Signal.used portion
  exact congrArg Finset.card (by ext; simp [inside,and_comm])

theorem touched.mono (p : touched D C) (s : C ⊆ E) : touched D E := by
  obtain ⟨i,x,y⟩ := p
  exact ⟨_,x,s y⟩

theorem portion_mono (D : Finset V) (s : C ⊆ E) : portion D C ≤ portion D E :=
  card_le_card (inter_subset_inter s Subset.rfl)

structure Source (c₀ : Settings V W) (P : Input V K) : Prop where
  geo : Stock c₀.γ c₀.d
  alt : Alt P.mat
  honest : Honest P

theorem Burst.children (b₀ : Burst c₀ R₀ F₀ P D (fork C h q l φ x a) α)
    (s : Source c₀ P) :
    let t := (atStage true R₀ (fork C h q l φ x a)).test
    Signal.Ticket (Finder.Pressure.blank W) t 0 α ∧
    ∀ j ∈ sons C x.m, touched D (part C x.m j) →
    ∃ θ, Burst c₀ R₀ F₀ P D (family C x.m x.q a j) θ ∧
      (j = hub c₀.v C x.m h →
        Signal.Ticket θ t (portion D C - portion D (part C x.m j)) α) := by
  obtain ⟨Z,M,r,w,t⟩ := b₀
  cases r with
  | fork m f =>
    dsimp only [Vault.Valid,Vault.fork] at w
    cases w with
    | fork br k =>
      have y := Vault.children br.low (fun i e =>
        (f _ e).solved (child_real k e) s.alt s.honest)
      have g := m.localize.passes br.center s.geo
        ((m.machine.answer br y s.alt s.honest).2 D) m.machine.align.active
      simp only [atStage,board,Vault.fork,m.register]
      refine ⟨g.enter _ t,fun j z p => ?_⟩
      unfold touched at p
      rw [part_def] at p
      obtain ⟨θ,u,v⟩ := g.step _ t j p
      refine ⟨θ,⟨_,_,f _ z,child_real k z,?_⟩,fun e => ?_⟩
      · simp only [family,part_def];exact u
      have b := e.trans m.count.symm
      have a := v b
      rw [← b,Signal.paid,← part_def,used,used] at a
      exact a

end
end FastLDMI.Global.Payout
