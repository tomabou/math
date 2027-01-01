import FastLDMI.Fen.Meter

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Cay
open Fen
open Global.Finder Arms Polar Shoal
noncomputable section

variable {V X K : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    [Field K] {s : Slots V} {δ : Finset X} {ι : V → X} {π : X → V}
    {x y : V → K} {u v : X → K} {i j k p : V} {z : X} {Q : X → ℤ} {q : V → ℤ}
    {a n m l : ℕ}

open TJ
variable {d : Frame δ ι π} {q₀ : ∀ i, Q (ι i) = q i}
    {t : Finset X} {f : Fin m → X → K} {c : ℕ → ℤ}

open Wave Reef
variable {e : Stop X n} {r : Note (Fin m) K}
    {W P T : List (Entry X K n m)} {L : List X} {β : Fin m}
    {F : TF.Book X K n} {o : Entry X K n m}
    {g : Cell (Stop X n) (Fin m) K}

open Dag
variable [DecidableEq K] {C : Board (Fin m) K} {J U : Finset (Fin m)}
    {α : Fin m} {σ τ ω : Wave.State (Fin m)} {b : Stop X n → Bool}
    {A : Stop X n → Wave.Column (Fin m) K} {ρ : Fin m → K} {ξ : Stop X n → K}
    {v₀ : Stamp C J α β σ (A e) (b e) r τ a}

variable {d₀ : Base s q ι π δ L β f F W Q C J U b}
    {eq : W = P ++ (e,r) :: T}
    {u₀ : Log C J α β A b (Reef.init β U) P σ l}
    {t₀ : target π k p (e,r) = some i}


section
variable {H E : Type} {D : H → Prop} {u : H → E → K} {Z L R P T : List E}
    {i j : E} {a b : E → K}

theorem unique (y : Useful D u Z) : Z.Nodup := by
  induction Z with
  | nil => simp
  | cons i Z ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ?_⟩
    · intro h
      obtain ⟨L,R,e⟩ := List.mem_iff_append.mp h
      obtain ⟨_,_,k,m⟩ := y (i::L) i R (by rw [e];rfl)
      exact m (k _ (.head _))
    intro L j R g
    obtain ⟨x,a,k,m⟩ := y (i::L) j R (by rw [g];rfl)
    exact ⟨x,a,(hush_cons.mp k).2,m⟩

theorem unique_split (y : Z.Nodup) (g : Z = L ++ i :: R) (z : Z = P ++ i :: T) :
    L = P ∧ R = T := by
  classical
  have index {L R : List E} (a : Z = L ++ i :: R) : Z.idxOf i = L.length := by
    rw [a] at y ⊢
    have q : i ∉ L := fun e => (List.nodup_append.mp y).2.2 _ e _ (.head _) rfl
    rw [List.idxOf_append_of_notMem q];simp
  obtain ⟨a,b⟩ := List.append_inj (g.symm.trans z) ((index g).symm.trans (index z))
  exact ⟨a,(List.cons.inj b).2⟩

def Same (a b : E → K) (Z : List E) :=
  ∀ L i R, Z = L ++ i::R → Hush a L → (a i = 0 ↔ b i = 0)

namespace Same
theorem tail (p : Same a b (j::Z)) (e : a j = 0) : Same a b Z :=
  fun L i R g y => p (j::L) i R (by rw [g];rfl) (hush_cons.mpr ⟨e,y⟩)

theorem head (p : Same a b (j::Z)) : a j = 0 ↔ b j = 0 := p [] j Z rfl hush_nil

theorem hush (p : Same a b (L ++ Z)) : Hush a L ↔ Hush b L := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.cons_append] at p
    rw [hush_cons,hush_cons,←p.head]
    exact and_congr_right fun q => ih (p.tail q)

theorem initial (p : Same a b Z) (e : Z = L ++ i :: R) :
    Hush a L ↔ Hush b L := by rw [e] at p;exact p.hush

theorem first (p : Same a b Z) : First a i Z ↔ First b i Z := by
  constructor
  · rintro ⟨L,R,e,w,n⟩
    exact ⟨_,_,e,(p.initial e).mp w,mt (p _ _ _ e w).mpr n⟩
  rintro ⟨L,R,e,w,n⟩
  have q := (p.initial e).mpr w
  exact ⟨_,_,e,q,mt (p _ _ _ e q).mp n⟩
end Same
end


end
end FastLDMI.Cay
