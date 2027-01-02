import NR15.Tier.TmSeed
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

variable {t l : ℕ} {u : Moment F} {A : ArrayIn F}

variable {k' : Fin n} {target : Prop}

variable {hand : Bool} {o : State F} {b : ℕ} {a : Arc F}
  {α β : ℤ} {γ : F} {y : Forecast F}

variable {z : Agenda F} {e : ℕ}
local notation "z₀" => report σ hand A o b a β γ

variable {cards : Fin n → Agenda F}

variable {cap goal : ℕ}
variable {N : Matrix (Fin n) (Fin n) F} {origin : Cabinet F}
  {pairs : Fin n → Fin n × Fin n}
local notation "pp" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst origin))))

variable {count date : ℕ → ℕ} {u₀ v₀ w₀ : Pile F}
  {i₀ j₀ k₀ r₀ : ℕ}
variable {originPin : ℕ}
local notation "id₀" => Prod.fst (pairs k)
local notation "slot₀" => bookSpine origin (Prod.fst (pairs k)) k h (cards k) count

namespace Desk
open NR53.Phys.Uncut
variable {lib : Vault.Library F}
  {panel : Grid F} {v : NR15.Small.Screen.Dual.View F}
set_option maxHeartbeats 700000
variable {B : Board F} {y₀ : ℕ} {u₁ : ℕ} 
  {I : Type*} {T : I → ℝ}
variable {route₀ : Route} {idx : Index}
local notation "cx" => eqRow D (Prod.fst (Prod.fst x))
local notation "bx" => Family.B (trimmed D (Prod.snd (Prod.fst (Prod.fst (Prod.fst x)))))
local notation "seed₀" => initial B (Fin.val i) (Fin.val j)
local notation "rows₀" => list B route₀ (Fin.val i) (Fin.val j)

theorem Exact.arc (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Ground R x color h K σ) (l : k.val < range B) (f : localArm rx color h k)
    (b : relevant B k.val = true) :
    Read seed₀ i j ((rows₀).2 (k.val+1)) (px k) (Petal.offset σ K D.c h k) := by
  rw [list]
  dsimp only
  rw [tab_in _ _ (Nat.succ_lt_succ l),plot,ite_eq_right (Nat.succ_ne_zero _),Nat.succ_sub_one,
    ite_eq_left b]
  simp [Read,initial,Solo.left,Solo.right,Solo.time,Solo.probe,e.cost,e.raw_eq m q.handle f.2.1 q.mono]

theorem Exact.merge (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Ground R x color h K σ) (r : Wedge.home R h = h) :
    Merge rx σ color px az K D.c h i j rows₀ seed₀ := by
  have g : Read seed₀ i j ((rows₀).2 0) az D.c := by
    rw [list]
    dsimp only
    rw [tab_in _ _ (Nat.succ_pos _),plot,ite_eq_left rfl]
    exact e.sender
  refine ⟨e.cost _,e.cost _,?_,⟨0,Nat.succ_pos _,g⟩,?_⟩
  · rintro (_|k') u
    · exact .inl g
    have v : k' < range B := Nat.lt_of_succ_lt_succ u
    let l : Fin n := ⟨k',v.trans_le e.le⟩
    by_cases b₀ : relevant B k' = true
    · have a : localArm rx color h l := (e.member r v).mp b₀
      exact .inr (.inl ⟨l,a,e.arc m q v a b₀⟩)
    refine .inr (.inr ?_)
    simp [list,tab_in _ _ (Nat.succ_lt_succ v),plot,b₀,Solo.probe]
  intro k f
  have l : k.val < range B := of_decide_eq_true ((e.paint k).trans f.2.1)
  exact ⟨k.val+1,Nat.succ_lt_succ l,e.arc m q l f ((e.member r l).mpr f)⟩

theorem Exact.side (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Ground R x color h K σ) (r : Wedge.home R h = h) (u : Outer rx color h i j) :
    Side R x color h K σ i j rows₀ seed₀ :=
  ⟨q,u,e.merge m q r,e.turn _⟩

end Desk
end NR15.Chamber

