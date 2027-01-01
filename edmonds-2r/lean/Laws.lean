import Eliminate

/-! # The local laws from the scalar transfer alone -/

open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank.Net
variable {I F : Type*} [Field F] {p q : Net I F} {S T : I → Prop} {i j k l : I}

theorem zero_sub (zero : ¬ p.N S) (sub : ∀ ⦃i⦄, T i → S i) :
    ¬ p.N T := fun n => zero (p.N_mono n sub)

variable [DecidableEq I]

theorem Frame.subset (fr : p.Frame S) (sub : ∀ ⦃i⦄, T i → S i) : p.Frame T :=
  fun i hi => fr i (sub hi)

theorem Same.zero (pq : Same p q) (zero : ¬ p.N S) : ¬ q.N S :=
  fun n => zero ((pq.scalar _).mpr n)

variable [Fintype I] [Infinite F]

theorem symmetry_zero (zero : ¬ p.N S) (hi : S i) (hj : S j) :
    p.H i j = 0 ↔ p.H j i = 0 := by
  have h := skew zero hi hj
  constructor
  · intro e
    rwa [e,zero_add] at h
  · intro e
    rwa [e,add_zero] at h

theorem pair_symm (zero : ¬ p.N (support [i,j])) :
    p.H i j ≠ 0 ↔ p.H j i ≠ 0 :=
  not_congr (symmetry_zero zero (by simp [support]) (by simp [support]))

theorem clique_or_empty (ha : p.Active) (singles : p.Singles T)
    (pairs : ∀ i, T i → ∀ j, T j → i ≠ j → ¬ p.N (support [i,j]))
    (shape : (∀ i, T i → ∀ j, T j → i ≠ j → p.H i j ≠ 0) ∨
      (∀ i, T i → ∀ j, T j → i ≠ j → p.H i j = 0)) :
    ¬ p.N T := by
  classical
  obtain ⟨q,pq,fr⟩ := normalize ha singles
  apply mt (pq.scalar T).mp
  have equiv (i : I) (hi : T i) (j : I) (hj : T j) (ne : i ≠ j) :
      p.H i j ≠ 0 ↔ q.H i j ≠ 0 :=
    pq.H (pairs i hi j hj ne) (by simp [support]) (by simp [support]) ne
  rcases shape with all|none
  · apply fr.complete_zero
    · intro i hi j hj ne
      have b : ∀ ⦃k⦄, support [i,j] k → T k := by
        simp [support]
        exact ⟨hi,hj⟩
      exact (fr.subset b).tests (pq.zero (pairs i hi j hj ne))
        (by simp [support]) (by simp [support])
    · exact fun i hi j hj ne => (equiv i hi j hj ne).mp (all i hi j hj ne)
  · apply fr.empty_zero
    intro i hi j hj
    by_cases ne : i = j
    · subst j
      exact (singleton_tests ((pq.singles singles) i hi) (i := i) rfl).2
    · exact not_ne_iff.mp (fun nz => (equiv i hi j hj ne).mpr nz (none i hi j hj ne))

omit [DecidableEq I] [Fintype I] [Infinite F] in
theorem threePairs {P : I → I → Prop} (ij : P i j) (ik : P i k) (jk : P j k)
    (ji : P j i) (ki : P k i) (kj : P k j) :
    ∀ u, support [i,j,k] u → ∀ v, support [i,j,k] v → u ≠ v → P u v := by
  simp only [support,List.mem_cons,List.not_mem_nil,or_false]
  rintro u (rfl|rfl|rfl) v (rfl|rfl|rfl) ne <;> first | assumption | exact (ne rfl).elim

omit [DecidableEq I] [Fintype I] [Infinite F] in
theorem swap_pair (zero : ¬ p.N (support [i,j])) : ¬ p.N (support [j,i]) := by
  apply zero_sub zero
  simp [support]

theorem triple_zero (ha : p.Active)
    (ij : ¬ p.N (support [i,j])) (ik : ¬ p.N (support [i,k])) (jk : ¬ p.N (support [j,k]))
    (shape : Triangle (p.E (support [])) i j k ∨
      RankTwo.Interaction.Independent (p.E (support [])) i j k) :
    ¬ p.N (support [i,j,k]) := by
  apply clique_or_empty ha
  · intro u hu
    simp only [support,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact Singles.of_zero ij _ (by simp [support])
    · exact Singles.of_zero ij _ (by simp [support])
    · exact Singles.of_zero ik _ (by simp [support])
  · exact threePairs (P := fun u v => ¬ p.N (support [u,v])) ij ik jk
      (swap_pair ij) (swap_pair ik) (swap_pair jk)
  · simp only [Triangle,RankTwo.Interaction.Independent,E_nil,not_ne_iff] at shape
    rcases shape with ⟨a,b,c⟩|⟨a,b,c⟩
    · exact Or.inl (threePairs (P := fun u v => p.H u v ≠ 0) a b c
        ((pair_symm ij).mp a) ((pair_symm ik).mp b) ((pair_symm jk).mp c))
    · have h {u v : I} (z : ¬ p.N (support [u,v])) (eq : p.H u v = 0) : p.H v u = 0 :=
        (symmetry_zero z (by simp [support]) (by simp [support])).mp eq
      exact Or.inr (threePairs (P := fun u v => p.H u v = 0) a b c (h ij a) (h ik b) (h jk c))

theorem empty_step (ha : p.Active) (hi : S i) (hj : S j) (hk : S k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (zero : ¬ p.N S)
    (empty : RankTwo.Interaction.Independent (p.E (support [])) i j k) :
    ¬ p.E (support [k]) i j := by
  obtain ⟨q,pq,fr⟩ := normalize ha (Singles.of_zero zero)
  have zq := pq.zero zero
  simp only [RankTwo.Interaction.Independent,E_nil,not_ne_iff] at empty
  have h {u v : I} (hu : S u) (hv : S v) (ne : u ≠ v) (eq : p.H u v = 0) :
      q.H u v = 0 :=
    not_ne_iff.mp (fun nz => (pq.H zero hu hv ne).mpr nz eq)
  have a := h hi hj ij empty.1
  have b := h hi hk ik empty.2.1
  have c := h hj hk jk empty.2.2
  apply mt (pq.edge zero (W := support [k]) (by simpa [support] using hk)
    hi hj (by simp [support,ik]) (by simp [support,jk]) ij).mp
  exact fr.empty_axis hi hj hk a b c
    ((symmetry_zero zq hj hk).mp c) ((symmetry_zero zq hi hk).mp b)

theorem pair_step (ha : p.Active) (hi : S i) (hj : S j) (hk : S k) (hl : S l)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
    (zero : ¬ p.N S)
    (absent : ¬ p.E (support []) i j) (indep : ¬ p.E (support []) k l)
    (nearK : p.E (support []) k j) (nearL : p.E (support []) l j)
    (kind : p.E (support []) k i ↔ p.E (support []) l i)
    (axisK : ¬ p.E (support [k]) i j) (axisL : ¬ p.E (support [l]) i j)
    (pairKL : ¬ p.E (support [j]) k l) (pairLK : ¬ p.E (support [j]) l k) :
    ¬ p.E (support [k,l]) i j := by
  obtain ⟨q,pq,fr⟩ := normalize ha (Singles.of_zero zero)
  have zq := pq.zero zero
  simp only [E_nil] at absent indep nearK nearL kind
  have a := not_ne_iff.mp (mt (pq.H zero hi hj ij).mpr absent)
  have b := not_ne_iff.mp (mt (pq.H zero hk hl kl).mpr indep)
  have nearK' := (pq.H zero hk hj jk.symm).mp nearK
  have nearL' := (pq.H zero hl hj jl.symm).mp nearL
  have e : q.H i k ≠ 0 ↔ q.H i l ≠ 0 :=
    (not_congr (symmetry_zero zq hi hk)).trans
      ((pq.H zero hk hi ik.symm).symm.trans
        (kind.trans ((pq.H zero hl hi il.symm).trans (not_congr (symmetry_zero zq hl hi)))))
  have sub : ∀ ⦃r⦄, support [k,l] r → S r := by
    simp [support]
    exact ⟨hk,hl⟩
  apply mt (pq.edge zero sub hi hj (by simp [support,ik,il]) (by simp [support,jk,jl]) ij).mp
  apply fr.interaction zq hi hj sub a
  · have c := (symmetry_zero zq hk hl).mp b
    have u := (singleton_tests zq hk).2
    have v := (singleton_tests zq hl).2
    simp [support,u,v,b,c]
  · simp [support,nearK',nearL']
  · by_cases ne : q.H i k ≠ 0
    · exact Or.inr (by simp [support,ne,e.mp ne])
    · exact Or.inl (by simp [support,not_ne_iff.mp ne,not_ne_iff.mp (mt e.mpr ne)])
  · have ijSub : ∀ ⦃r⦄, support [j] r → S r := by simpa [support] using hj
    have u := mt (pq.edge zero ijSub hk hl (by simp [support,jk.symm])
      (by simp [support,jl.symm]) kl).mpr pairKL
    have v := mt (pq.edge zero ijSub hl hk (by simp [support,jl.symm])
      (by simp [support,jk.symm]) kl.symm).mpr pairLK
    simp [support,u,v]
  · have u := mt (pq.edge zero (W := support [k]) (by simpa [support] using hk)
      hi hj (by simp [support,ik]) (by simp [support,jk]) ij).mpr axisK
    have v := mt (pq.edge zero (W := support [l]) (by simpa [support] using hl)
      hi hj (by simp [support,il]) (by simp [support,jl]) ij).mpr axisL
    simp [support,u,v]

theorem local_laws (ha : p.Active) (R : List I) :
    LocalLaws R p.N p.E where
  reverse := by
    intro i j _ zero
    simpa only [E_nil] using (pair_symm zero).mp
  triple := by
    intro i j k _ zij zik zjk shape
    exact triple_zero ha zij zik zjk shape
  emptyStep := by
    intro i j k nd zero empty
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    exact empty_step ha (by simp [support]) (by simp [support]) (by simp [support])
      nd.1.1 nd.1.2.1 nd.2.1.1 zero empty
  pairStep := by
    intro i j k l nd zero
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    exact pair_step ha (by simp [support]) (by simp [support]) (by simp [support])
      (by simp [support]) nd.1.1 nd.1.2.1 nd.1.2.2.1 nd.2.1.1 nd.2.1.2.1 nd.2.2.1.1 zero

theorem rules (ha : p.Active) : Rules p.N p.E := by
  let d : Residual I := fun A B => p.N (fun i => B i ∨ A i)
  have elim : EliminationLaws p.N d p.E := by
    constructor
    · intro R T _ _
      have e : (fun i => support T i ∨ support R i) = support (T++R) :=
        funext fun _ => propext List.mem_append.symm
      simp only [d,e]
    · intro R i j _ nz
      exact p.E_mono nz (by simp [support])
  apply elim.toRules
  intro R _
  by_cases z : p.N (support R)
  · have nonzero (T : I → Prop) : d (support R) T := p.N_mono z (fun _ => Or.inr)
    exact ⟨fun _ h => (h (nonzero _)).elim,fun _ h => (h (nonzero _)).elim,
      fun _ h => (h (nonzero _)).elim,fun _ h => (h (nonzero _)).elim⟩
  obtain ⟨x,_,ok,n,e⟩ := p.generic_move ha (support R)
  have sn : d (support R) = (p.move x).N := funext fun T => propext (n T z).symm
  have se : after p.E R = (p.move x).E :=
    funext fun T => funext fun i => funext fun j => propext (e T i j).symm
  rw [sn,se]
  exact local_laws ok.2 R

end SymbolicRank.Net

#print axioms SymbolicRank.Net.rules

