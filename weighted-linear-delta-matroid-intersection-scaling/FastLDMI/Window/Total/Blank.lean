import FastLDMI.Window.Total.Prepare

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}
variable [DecidableEq K] {W W₁ : H V → Record (H V)} {X : Sheet (H V) K}
  {C : Clerk (H V) K} {κ : ℕ}

def emptyTrace (V : Type) : Trace V := ⟨fun _ => 0,fun _ => none,id⟩

def cold (e : Bank V K) : Papers V K :=
  ⟨⟨e,e,fun _ => 0,fun _ => none⟩,emptyTrace V,fun _ => reset V,fun _ => true⟩

omit [Fintype V] [DecidableEq V] [DecidableEq K] [Field K] in
theorem never (i : V) : ¬(emptyTrace V).on i := Nat.lt_irrefl 0

theorem start {e : Bank (H V) K} (w : e.Serves (display x t) κ)
    (b : Base x.m (tight x.q x.B) t) (j : Function.Injective r) :
    Prepared (display x t) (display x t) r κ (cold e) := by
  have n (i : H V) : ¬ (cold e).trace.on i := never i
  refine ⟨⟨w,w,?_,?_,?_,fun _ _ => ⟨rfl,rfl⟩,b.proper.fix,fun i v => (n i v).elim⟩,
    fun i v => (n i v).elim,⟨fun _ _ h => (Nat.lt_irrefl 0 h).elim,
      fun i v => (n i v).elim,fun i v => (n i v).elim⟩,source_key _ _,⟨j,?_,fun i _ _ v =>
      (n _ v).elim⟩⟩
  · constructor <;> intro i <;> first | exact fun h => (n i h).elim | exact fun _ h => (n i h).elim
  · refine ⟨b.proper,b.proper,rfl,fun i _ _ h => (n i h).elim,
      fun i _ h => (n i h).elim,fun i v => (v rfl).elim,?_⟩
    intro i j _
    simp [cold]
  · constructor
    · exact fun i h => (n i h).elim
    · exact fun i h => (n i h).elim
    exact fun i h => (n i h).elim
  intro i h _
  rw [h]
  exact ⟨Subset.refl _,fun _ _ _ y _ => y⟩

theorem zero {e : Bank (H V) K} (x : Store V K) (t : Finset V) :
    let a := cold e
    Bound.reopens (display x t) (display x t) a.clerk a.trace a.keep = 1 := by
  simp [Bound.reopens,Bound.growth,Bound.light,Cost.spent,Cost.weightOf,cold,never]

theorem connect (w : Departure x t s P Y L d u c θ)
    (l : ∀ i, r i < m) (b : Function.Injective r) {keep : H V → Bool}
    (a : C.Accurate (stage P.mate x d u) t κ)
    (k : Relay.Results (display x t) (display (stage P.mate x d u) t) s r m W z W₁)
    (p : Pinned (display x t) s r W)
    (h : Compass C z (display (stage P.mate x d u) t)
      (display (advance P.mate x d u) t) r keep) :
    let y := stage P.mate x d u
    Prepared (display y t) (display (release y) t) r κ ⟨C,z,W₁,keep⟩ := by
  obtain ⟨v,e,f⟩ := k.named
  have q : Frontier (stage P.mate x d u) t z := by rw [f];exact w.frontier l b e
  obtain ⟨x₀,y₀⟩ := w.handover l b a k p
  refine ⟨x₀,draft a q,⟨y₀,?_,fixed_source a q⟩,source_key _ _,h⟩
  intro i n
  cases i with
  | inl i => rfl
  | inr i =>
    change z.on _ at n
    rw [f] at n
    exact ((w.lowering l v).right i n).elim

end Total

end
end FastLDMI.Gliding
