import NR15.DP.Source

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

def Miss (R V : Finset ℕ) (A : Columns F) (a b : Col F) : Prop :=
  ∃ C : Cut V R A, C.Tag a ∧ C.Tag b

def Compared (R V : Finset ℕ) (A : Columns F) (a b : Col F) : Prop :=
  Miss R V A a b ∨ ∃ P, Best R (Pair V A a b) P

theorem Miss.swap (u : Miss R V A a b) : Miss R V A b a := by
  obtain ⟨C,h,k⟩ := u
  exact ⟨C,k,h⟩

theorem Miss.zero (u : Vanish R b) : Miss R V A a b :=
  ⟨Cut.single V R A a,Cut.single_tag ..,Cut.Tag.vanish fun _ hi _ => u _ hi⟩

theorem Miss.fail (u : Miss R V A a b) (pr : P ⊆ R) : ¬ Pair V A a b P := by
  obtain ⟨C,h,k⟩ := u
  exact h.no_pair k pr

theorem Compared.swap (u : Compared R V A a b) : Compared R V A b a := by
  rcases u with h|⟨P,h⟩
  · exact .inl h.swap
  · exact .inr ⟨P,h.swap⟩

theorem Compared.unsub (u : Compared R V A a (b - t • a)) : Compared R V A a b := by
  rcases u with ⟨C,w,k⟩|⟨P,h⟩
  · exact .inl ⟨C,w,k.unsub w⟩
  · exact .inr ⟨P,h.unsub⟩

theorem Compared.recover (g : Triangle R V A) (live : Alive R V A)
    {C : Cut V R A} (ca : C.Tag a) (ha : Present R a) (cc : C.Tag c)
    (hc : Present R c) (e : ∀ i ∈ R, i ∉ C.part → d i = b i)
    (u : Compared R V A a b) : Compared R V A c d := by
  rcases u with ⟨B,w,v⟩|⟨P,h⟩
  · obtain ⟨U,l,r,_⟩ := Cut.merge g live ha ca w
    exact .inl ⟨U,cc.up l,(v.up r).change
      fun i hi ni => e i hi (fun t => ni (l.1 t))⟩
  obtain ⟨Q,p⟩ := chain_ex g C.rows C.sub c
  exact .inr ⟨_,ca.mend g live h cc hc e p⟩

theorem Ends.compare (e : Ends R a b i) (g : Triangle R V A) (live : Alive R V A)
    (ord : Ordered R V) (hr : i ∈ R) (v : a i ≠ 0) (z : b i = 0)
    (ih : ∀ c d : Col F, (∀ j ∈ R, i ≤ j → c j = 0 ∧ d j = 0) → Compared R V A c d) :
    Compared R V A a b := by
  by_cases hb : Present R b
  · by_cases hi : i ∈ V
    · rcases ih _ _ (e.lower g hi z) with ⟨C,hc,hd⟩|⟨P,h⟩
      · obtain ⟨U,l,m⟩ := C.add hi hr hc
        let a' := Function.update a i 0
        have q : ∀ j ∈ R, i ≤ j → A i j = 0 ∧ a' j = 0 := by
          intro j hj le
          refine ⟨g i hi j hj le,?_⟩
          rcases le.eq_or_lt with rfl|lt
          · exact Function.update_self ..
          · exact (Function.update_of_ne lt.ne' _ _).trans (e _ hj lt).1
        have eq : ∀ j ∈ R, j ∉ U.part → a j = a' j := by
          intro j _ nj
          exact (Function.update_of_ne (show j ≠ i from fun f =>
            nj (by rw [m,f]; exact mem_insert_self ..)) _ _).symm
        exact ((ih _ _ q).recover g live (hc.up l) (live i hi) (hd.up l) hb eq).swap
      · exact .inr ⟨_,e.best g hi hr v z h⟩
    obtain ⟨j,hj⟩ := hb.peak
    exact .inr ⟨_,e.base g ord hr hi v z hj⟩
  exact .inl (Miss.zero (not_present.mp hb))

theorem Ends.orient (e : Ends R a b i) (g : Triangle R V A) (live : Alive R V A)
    (ord : Ordered R V) (hr : i ∈ R) (v : a i ≠ 0)
    (ih : ∀ c d : Col F, (∀ j ∈ R, i ≤ j → c j = 0 ∧ d j = 0) → Compared R V A c d) :
    Compared R V A a b := by
  let t := b i / a i
  apply Compared.unsub (t:=t)
  have e' : Ends R a (b - t • a) i := by
    intro j hj l
    obtain ⟨r,s⟩ := e _ hj l
    simp [r,s]
  exact e'.compare g live ord hr v (by simp [t,div_mul_cancel₀ _ v]) ih

theorem compare_all (g : Triangle R V A) (live : Alive R V A) (ord : Ordered R V)
    (a b : Col F) : Compared R V A a b := by
  classical
  suffices ∀ n : ℕ, ∀ c d : Col F, (∀ j ∈ R, n ≤ j → c j = 0 ∧ d j = 0) →
      Compared R V A c d by
    apply this (R.sup id + 1)
    exact fun j hj l => False.elim ((Nat.not_succ_le_self _) (l.trans (le_sup (f:=id) hj)))
  intro n
  induction n with
  | zero =>
    intro c d h
    exact .inl (Miss.zero fun _ hj => (h _ hj (Nat.zero_le _)).2)
  | succ i ih =>
    intro c d e
    by_cases h : i ∈ R ∧ (c i ≠ 0 ∨ d i ≠ 0)
    · obtain ⟨hr,v|v⟩ := h
      · exact Ends.orient e g live ord hr v ih
      · exact (Ends.orient (a:=d) (b:=c) (fun j hj l => (e _ hj l).symm) g live ord hr v ih).swap
    apply ih
    intro j hj l
    rcases l.eq_or_lt with rfl|lt
    · exact ⟨by_contra fun q => h ⟨hj,.inl q⟩,by_contra fun q => h ⟨hj,.inr q⟩⟩
    exact e _ hj lt

theorem miss_iff (g : Triangle R V A) (live : Alive R V A) (ord : Ordered R V) :
    Miss R V A a b ↔ ¬ ∃ P ⊆ R, Pair V A a b P := by
  refine ⟨fun h ⟨_,p,u⟩ => h.fail p u,?_⟩
  intro w
  rcases compare_all g live ord a b with h|⟨P,h⟩
  · exact h
  exact False.elim (w ⟨P,h.sub,h.ok⟩)

end NR15.DP
