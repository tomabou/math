import Rank2.Minimum.Target

/-! Compare both orders for each relevant site and keep the least sum. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Sweep
open Internal Code Large Large.Flow
variable {θ φ : Line m → Bool} {z₁ z₂ : Peak} {c₀ : Peak × Peak}
  {W : Wire} {x₀ : W K} {G : Area m} {L : List (Fin m)}

variable [DecidableEq K] {d₁ d₂ : Choice m}



def see (S U : Area m) (θ φ : T → Bool) (N : ℕ) (i : Fin m) :
    Flow (Board m) (Board m) (Peak × Peak) :=
  (twin S U θ φ N (i,0)).withData .snd (fun _ => .fst)

def board (l : Log m K) (B : Mid m K) (x y : Fin m → K) (u : T → K) : Board m K :=
  (l.raw,duo B x y u)

theorem see_ok (ha : Ready g h B x u) (hb : Ready g h B y u)
    (hx : Within S x) (hy : Within U y) (θ φ : T → Bool) (N : ℕ) (i : Fin m)
    (hk : 2*(S.card+1) ≤ k) (hk' : 2*(U.card+1) ≤ k) (l : Log m K) :
    ∃ c, BothSeen B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) i N c ∧
      Holds (see S U θ φ N i) (height g) (board l B x y u) (board l B x y u) c
        (2*fee k N) (guardH k N h) := by
  obtain ⟨c,hc,_,ht⟩ := twin_ok ha hb hx hy θ φ N (i,0) hk hk'
  have h₁ : Meets ((.snd : Code (Board m) (Duo m)).run (height g) (board l B x y u))
      (duo B x y u) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.fst : Code (Both (Board m) Scalar) (Board m)).run (height g)
      (board l B x y u,entry B x (Lens.chooseRow θ u) i 0 c.1)) (board l B x y u) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact ⟨c,hc,(ht.withData (g:=fun _ => .fst) h₁ h₂).weaken (by omega) (by omega)⟩

def scan (S U : Area m) (θ φ : T → Bool) (N : ℕ) :
    List (Fin m) → Choice m → Flow (Board m) (Board m) (Choice m)
  | [],d => ret d
  | i::L,d => (see S U θ φ N i).bind fun p =>
    (prefer d (propose i p)).bind (scan S U θ φ N L)

theorem scan_ok (ha : Ready g h B x u) (hb : Ready g h B y u)
    (hx : Within S x) (hy : Within U y) (θ φ : T → Bool)
    (hk : 2*(S.card+1) ≤ k) (hk' : 2*(U.card+1) ≤ k) (l : Log m K)
    (hG : ∀ i ∈ L, i ∈ G)
    (hd : d₁.Valid B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) G N) :
    ∃ d₂, d₂.Valid B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) G N ∧
      (∀ i ∈ L, Beats B x y (Lens.chooseRow θ u) (Lens.chooseRow φ u) N i d₂) ∧
      d₂.key ≤ d₁.key ∧
      Holds (scan S U θ φ N L d₁) (height g) (board l B x y u) (board l B x y u) d₂
        (L.length*(2*fee k N+8)) (guardH k N h) := by
  induction L generalizing d₁ with
  | nil =>
    rw [scan]
    exact ⟨d₁,hd,by simp,le_rfl,(ret_spec ..).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | cons i L ih =>
    obtain ⟨c,hs,hw⟩ := see_ok ha hb hx hy θ φ N i hk hk' l
    obtain ⟨d,hc,hb',hh,he⟩ := prefer_ok hs (hG i List.mem_cons_self) hd (board l B x y u) g
    obtain ⟨d',hd',hm,hl,hz⟩ := ih (fun i hi => hG _ (List.mem_cons_of_mem _ hi)) hc
    rw [List.length_cons,Nat.succ_mul,scan]
    refine ⟨d',hd',?_,hl.trans hh,(hw.bind (he.bind (f:=scan S U θ φ N L) hz)).weaken
      (by omega) (by omega)⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact hb'.mono hl
    exact hm _ hr

end Sweep
end Rank2.Local

