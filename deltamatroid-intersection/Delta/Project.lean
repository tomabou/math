module

public import Delta.Parts
public import Delta.Kernel

/-! Costed simultaneous compression of both row alternatives. -/
@[expose] public section

namespace Delta
open View Polynomial Matrix Mode
noncomputable section

def layer (p D : ℕ) := fee p D * (Nat.clog 2 D + 1)

theorem fee_le_layer (p D : ℕ) : fee p D ≤ layer p D :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem area_le_layer (p D : ℕ) : p*D ≤ layer p D :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (fee_le_layer _ _)

theorem size_le_layer {p : ℕ} (hp : 0 < p) (D : ℕ) : D ≤ layer p D :=
  (Nat.le_mul_of_pos_left _ hp).trans (area_le_layer _ _)

theorem kcost_bound {n m D : ℕ} (p : ℕ) (hn : n ≤ m) (hd : m ≤ D) :
    kcost p D n ≤ 400*layer p D*m := by
  calc
    _ ≤ 400*fee p D*m*(Nat.clog 2 D+1) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hn) (Nat.add_le_add_right (Nat.clog_mono_right _ (hn.trans hd)) _)
    _ = _ := by unfold layer; ring

variable {W F : Type*} [Field F] {r : Rate} {D p m : ℕ}
    {I J E : Type} [Fintype I] [Fintype J] [Fintype E] {Γ : View W F}

theorem chooseP {A B : W → Matrix (Pair I) J F[X]} (σ : I → Mode)
    {s : J → ℕ} (ha : Γ.HasP A) (hb : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) 0 s) :
    BuildP r Γ (Fintype.card (Pair I) * (mass s + Fintype.card J) * 1)
      (fun w => pick (A w) (B w) σ) := by
  refine buildBounded (s := s) (fun w hw => (ba w hw).pick (bb w hw) σ) ?_
  intro i j k _
  cases h : σ (key i) <;> simp only [pick,of_apply,h,coeff_add]
  · exact (ha i j k).build
  · exact (hb i j k).build
  · exact (ha i j k).plus (hb i j k)

variable {G : W → Matrix I (I ⊕ J) F[X]} {A B : W → Matrix J (I ⊕ J) F[X]}
    {s : I ⊕ J → ℕ}

def Projected (G : W → Matrix I (I ⊕ J) F[X]) (A B : W → Matrix J (I ⊕ J) F[X])
    (s : I ⊕ J → ℕ) (Γ : View W F) :=
  (∀ w, Γ.live w → ¬ Onto (G w)) ∨
  ∃ (U : W → Matrix (I ⊕ J) J F[X]) (t : J → ℕ),
    Γ.HasP (fun w => A w * U w) ∧ Γ.HasP (fun w => B w * U w) ∧ mass t ≤ mass s ∧
    ∀ w, Γ.live w → BasisFor (G w) (U w) ∧ Bound (A w * U w) 0 t ∧ Bound (B w * U w) 0 t

theorem project (f : Fast W F r D p)
    (e : Limits r D (Fintype.card I) (Fintype.card (I ⊕ J)) (mass s))
    (hg : Γ.HasP G) (ha : Γ.HasP A) (hb : Γ.HasP B)
    (bg : ∀ w, Γ.live w → Bound (G w) 0 s)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) 0 s) :
    Plan r Γ (500*layer p D*Fintype.card (I ⊕ J)) (Projected G A B s) := by
  let m := Fintype.card (I ⊕ J)
  have hm : m = Fintype.card I + Fintype.card J := Fintype.card_sum
  have he : m ≤ 5 * Fintype.card I := e.narrow
  have hp : 0 < m := by have := e.pos; omega
  have hl : 2*m ≤ r.limit := by have := e.lim; omega
  have hd : m ≤ D := he.trans e.size
  have hj : Fintype.card J ≤ m := by omega
  have hs : mass s ≤ D := by have := e.room; omega
  have hc : kcost p D (Fintype.card I) + (14*p*m*D + 14*p*m*D) ≤ 500*layer p D*m := by
    have h₁ := kcost_bound p (show Fintype.card I ≤ m by omega) hd
    have h₂ := Nat.mul_le_mul_right m (area_le_layer p D)
    linarith only [h₁,h₂,Nat.zero_le (layer p D*m)]
  refine Plan.weaken ((kernel f J hm e hg bg).bind ?_) hc
  rintro Δ g (hf|⟨U,t,hu,ht,kv⟩)
  · exact Plan.pure (.inl hf)
  have ht' := ht.trans hs
  have xa := f.uneven hp hl hd hj le_rfl hj hs ht' (ha.mono g) hu
    (fun w hw => ba _ (g.1 _ hw)) (fun w hw => (kv _ hw).2)
  have xb := f.uneven hp hl hd hj le_rfl hj hs ht' (hb.mono g) hu
    (fun w hw => bb _ (g.1 _ hw)) (fun w hw => (kv _ hw).2)
  refine (xa.both xb (fun _ _ h v => v.mono h) (fun _ _ h v => v.mono h)).post ?_
  intro Λ a h
  refine .inr ⟨U,t,h.1,h.2,ht,fun w hw => ?_⟩
  have hh := kv w (a.1 w hw)
  exact ⟨hh.1, (ba _ ((g.trans a).1 _ hw)).mul hh.2, (bb _ ((g.trans a).1 _ hw)).mul hh.2⟩

end
end Delta
