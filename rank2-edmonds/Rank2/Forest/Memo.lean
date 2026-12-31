import Rank2.Forest.Seal
import Rank2.Forest.Revive

/-! Epoch evidence, encoded by two low-degree nonzero tests with
independently chosen coefficients for the full and masked row. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {m : ℕ} {J T U K : Type} [Field K] {A B D : Support m}
    {P : Palette m U T K} {R : Matrix (Line m) J K} {ρ : Option J → U}
    {a : Left m K} {b : Right m K} {z : Fin m → KeyVec m U T}
    {i j u v : Fin m} {p q : Line m} {c : U}

def Observes (P : Palette m U T K) (z : Fin m → KeyVec m U T) (a : Left m K) :=
  ∀ i, Duo.row P.read (z i) = Internal.row a i

def detectorExpr (c : U) (p q : Line m) (i : Fin m) : KeyVec m U T :=
  fun k => entry p c * Sum.var (.core q (i,k)) - entry q c * Sum.var (.core p (i,k))

theorem detector_obs (P : Palette m U T K) (c : U) (p q : Line m) :
    Observes P (detectorExpr c p q) (detector (probe P c) p q * P.C) := by
  intro i
  ext ⟨⟩ k
  rw [Internal.row_apply,detector_apply,Space.residual_apply]
  simp only [Duo.row,detectorExpr,Matrix.of_apply,Sum.value_sub,Sum.value_mul,entry_value,
    Sum.value_var]
  rfl

theorem detector_bound : Budget (detectorExpr (T := T) c p q i) 18 := by
  intro k
  rw [detectorExpr,Sum.weight_sub]
  exact Nat.add_le_add (Sum.weight_mul ..) (Sum.weight_mul ..)

def rowExpr (p : Line m) (i : Fin m) : KeyVec m U T :=
  fun k => Sum.var (.core p (i,k))

theorem row_obs (P : Palette m U T K) (p : Line m) :
    Observes P (rowExpr p) (Space.atRow P.C p) := by
  intro i
  ext ⟨⟩ k
  simp [Duo.row,rowExpr,Palette.read]

theorem row_bound : Budget (rowExpr (U := U) (T := T) p i) 3 := fun _ => le_rfl

def maskedExpr (A : Support m) (z : Fin m → KeyVec m U T) (i : Fin m) : KeyVec m U T :=
  if A i then z i else 0

theorem Observes.masked (h : Observes P z a) (A : Support m) :
    Observes P (maskedExpr A z) (a * mask A K) := by
  intro i
  rw [row_masked,maskedExpr]
  split
  · exact h _
  · rfl

theorem masked_bound {n : ℕ} (h : Budget (z i) n) (A : Support m) :
    Budget (maskedExpr A z i) n := by
  rw [maskedExpr]
  split
  · exact h
  · exact Budget.zero.mono (Nat.zero_le _)

structure Mark (J : Type) (u v : Fin m) where
  c : Option J
  i : Fin m
  j : Fin m
  tag : Tag
  first : pairMask u v i = true
  second : pairMask u v j = true

namespace Mark

def test (ρ : Option J → U) (z : Fin m → KeyVec m U T) (a : Mark J u v) :=
  Test.single (localExpr z (ρ a.c) a.i a.j a.tag)

theorem test_bound {n : ℕ} (a : Mark J u v) (h : ∀ i, Budget (z i) n) :
    (test ρ z a).weight ≤ 7776*n+5 := by
  rw [test,Test.weight_single]
  exact Nat.add_le_add_right (localExpr_weight _ (h _) (h _)) _

theorem raises (ho : Observes P z a) (hρ : ∀ j, Forest.extend b (actual R) j = probe P (ρ j))
    {k : Mark J u v} (he : (test ρ z k).value P.read ≠ 0) :
    Breach a P.C b R u v := by
  rw [test,Test.value_single,localExpr_value _ (ho _) (ho _)] at he
  exact ⟨k.c,by rw [hρ]; exact Tag.small _ _ _ _ _ _ _ k.first k.second he⟩

theorem choose (ho : Observes P z a) (hρ : ∀ j, Forest.extend b (actual R) j = probe P (ρ j))
    (he : Breach a P.C b R u v) : ∃ k : Mark J u v, (test ρ z k).value P.read ≠ 0 := by
  obtain ⟨c,hc⟩ := he
  rw [hρ] at hc
  obtain ⟨i,j,hi,hj,t,ht⟩ := Tag.fail hc
  refine ⟨⟨c,i,j,t,hi,hj⟩,?_⟩
  rw [test,Test.value_single,localExpr_value _ (ho _) (ho _)]
  exact ht

end Mark

structure Memo (J : Type) (D A : Support m) where
  u : Fin m
  v : Fin m
  target : A u = true
  first : D u = true
  second : D v = true
  full : Mark J u v
  part : Mark J u v

namespace Memo

def guards (ρ : Option J → U) (z : Fin m → KeyVec m U T) (k : Memo J D A) :=
  [k.full.test ρ z,k.part.test ρ (maskedExpr A z)]

theorem guards_bound {n : ℕ} (k : Memo J D A) (h : ∀ i, Budget (z i) n) :
    weight (guards ρ z k) ≤ 15552*n+10 := by
  rw [guards,weight_cons,weight_cons,weight_nil]
  have := Mark.test_bound (ρ := ρ) k.full h
  have := Mark.test_bound (ρ := ρ) k.part (fun i => masked_bound (h i) A)
  omega

theorem recover (ho : Observes P z a) (hρ : ∀ j, Forest.extend b (actual R) j = probe P (ρ j))
    {k : Memo J D A} (he : Clear P.read (guards ρ z k)) :
    Record D A a P.C b R k.u k.v := by
  simp only [guards,clear_cons] at he
  exact ⟨k.target,k.first,k.second,Mark.raises ho hρ he.1,
    Mark.raises (ho.masked A) hρ he.2.1⟩

theorem save (ho : Observes P z a) (hρ : ∀ j, Forest.extend b (actual R) j = probe P (ρ j))
    (he : Record D A a P.C b R u v) : ∃ k : Memo J D A, Clear P.read (guards ρ z k) := by
  obtain ⟨f,hf⟩ := Mark.choose ho hρ he.full
  obtain ⟨p,hp⟩ := Mark.choose (ho.masked A) hρ he.part
  exact ⟨⟨u,v,he.inTarget,he.first,he.second,f,p⟩,
    clear_cons.mpr ⟨hf,clear_cons.mpr ⟨hp,clear_nil⟩⟩⟩

end Memo
end Rank2.Forest.Circuit
