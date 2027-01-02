import NR15.WP.Bus

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}

structure Desk (n : ℕ) (conf : Source.Params) (root : ℕ) (L : List (Action F))
    (p : Atlas R V A) (r : Reply F) : Prop where
  num : r.1.1 = root
  clean : Clear n conf.1.1 r.2.1 p
  book : Atlas.Lists r.2.2 L

theorem Desk.refresh (d : Desk n conf root L p r₀) (e : q.key = p.key) :
    Desk n conf root L q r₀ := by
  obtain ⟨N,⟨⟨a,b,v,g,f⟩,u⟩,m⟩ := d
  refine ⟨N,⟨⟨a,b,v,g,e.trans f⟩,?_⟩,m⟩
  intro i hi;rw [e];exact u i hi

theorem Relay.insert (k : Relay chan conf z) (d : Desk n conf root L p r₀)
    (a : Action F) :
    ∃ r₁, chan (z,false,r₀) [WP.push a] (z,false,r₁) 0 ∧ Desk n conf root (L ++ [a]) p r₁ :=
  ⟨_,k.send _ _ rfl rfl,d.num,d.clean,d.book.push a⟩

theorem Relay.erase (k : Relay chan conf z)
    (d : Desk n conf root (L ++ [act₀]) p r₀) :
    ∃ r₁, chan (z,false,r₀) [WP.pop F] (z,false,r₁) 0 ∧ Desk n conf root L p r₁ := by
  refine ⟨_,k.send _ _ rfl rfl,d.num,d.clean,?_,?_⟩
  · change r₀.2.2.1-1 = _
    simp [d.book.1]
  intro j hj
  have h := d.book.2 j (by simpa using Nat.lt_succ_of_lt hj)
  rw [List.getElem_append_left hj] at h
  exact h

theorem Relay.begin (k : Relay chan conf z) (d : Desk n conf root L p r₀)
    (t : ℕ) :
    ∃ r₁, chan (z,false,r₀) [WP.beginRoot F t] (z,false,r₁) 0 ∧ Desk n conf t L p r₁ :=
  ⟨_,k.send _ _ rfl rfl,rfl,d.clean,d.book⟩

theorem Relay.exit (k : Relay chan conf z) (d : Desk n conf root L p r₀) :
    ∃ r₁, chan (z,false,r₀) [WP.quit F] (z,true,r₁) 0 ∧ Desk n conf 0 L p r₁ :=
  ⟨_,k.send _ _ rfl rfl,rfl,d.clean,d.book⟩

theorem Relay.combine (k : Relay chan conf z) (d : Desk n conf root L p r₀)
    (g : DP.Open R V A) (x : i < n) (y : j < n) (u : Present R a)
    (v : p.Agrees i a) (w : p.Agrees j a) :
    ∃ q r₁, chan (z,false,r₀) [WP.weld F i j] (z,false,r₁) 0 ∧
      Desk n conf root L q r₁ ∧ p.Weld q i j := by
  obtain ⟨q,h,l⟩ := d.clean.join x y g u v w
  exact ⟨q,_,k.send _ _ rfl rfl,⟨d.num,l,d.book⟩,h⟩

end NR15.WP
