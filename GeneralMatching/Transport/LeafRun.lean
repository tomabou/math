import GeneralMatching.Transport.LeafState

namespace GM.Leaves
open WM WM.Root WM.BinaryNear WM.Near
open WM.Flow (Changes)
noncomputable section

variable {L q U : ℕ} {d : Changes} {b l : ListE} {x : Item → ℕ}
   {e : Item} {s : Mem}

theorem total_erase (nd : l.Nodup) (he : e ∈ l) (x : Item → ℕ) (z : ℕ → ℝ) :
    FlowLP.cost l.toFinset x (gap z) =
    x e * gap z e + FlowLP.cost (l.erase e).toFinset x (gap z) := by
  let f := fun i : Item => (x i:ℝ) * gap z i
  unfold FlowLP.cost
  rw [List.sum_toFinset _ nd,List.sum_toFinset _ (nd.erase e)]
  exact ((List.perm_cons_erase he).map f).sum_eq

theorem Active.after (data : Trans.Data L q U d b) (large : 1 ≤ L)
    (h : Active L q U b x s l) (he : e ∈ l) :
    Active L q U b x (post L q s (src e) (dst e) (Trans.normalized U x e)) (l.erase e) := by
  have perm := List.perm_cons_erase he
  have sub := h.sub he
  have small := fits data sub
  have hv := wide data large sub
  refine ⟨List.erase_subset.trans h.sub,h.nd.erase _,h.free.sub List.erase_subset,
    (h.left.perm perm).remove small.1,(h.right.perm (perm.map swap)).remove small.2,?_,?_⟩
  · intro z
    have eq := h.gain z
    rw [total_erase h.nd he] at eq
    change _ = (U:ℝ)*Flow.gain (Chain.n L)
      (move (Chain.n L) s.2.1 (src e) (dst e) (Trans.normalized U x e)) z
    unfold front back at hv
    unfold move
    rw [Flow.plus_one hv.2,Flow.plus_one hv.1,eq_sub_iff_add_eq'.mpr eq]
    unfold Trans.normalized gap front back
    have hu : (U:ℝ) ≠ 0 := by exact_mod_cast data.pos.ne'
    field_simp
    ring
  · intro i hi hn
    change Trie.price (2*L)
      (Trie.put (2*L) s.2.2 (address q e,Trans.normalized U x e)) (address q i) = _
    by_cases same : i = e
    · subst i
      simp [Trie.price,Trie.lookup,Trie.put]
    · have ne : address q i ≠ address q e :=
        fun eq => same (List.inj_on_of_nodup_map data.simple hi sub eq)
      simp only [Trie.price,Trie.lookup,Trie.put,Trie.get_set_ne _ _ _ (data.key sub) (data.key hi) ne]
      exact h.written i hi (fun hm => hn ((List.mem_erase_of_ne same).mpr hm))

theorem Active.one (data : Trans.Data L q U d b) (large : 1 ≤ L)
    (h : Active L q U b x s l) (hn : l ≠ []) :
    ∃ e ∈ l, Active L q U b x (tick L q s) (l.erase e) := by
  unfold tick
  cases hl : Trie.summary s.1.1.2 with
  | some p =>
    obtain ⟨i,hi,hit,eq⟩ := read_row h.left hl
    subst p
    have eq := left_amount data large h hi hit
    change Gain.price (Chain.n L) s.2.1 (Direct.left (src i)) = _ at eq
    simp only [Option.elim,ends,eq]
    exact ⟨i,hi,h.after data large hi⟩
  | none =>
    cases hr : Trie.summary s.1.2.2 with
    | some p =>
      obtain ⟨i,hi,hit,eq⟩ := read_row h.right hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      subst p
      have eq := right_amount data large h hj hit
      change 0 - Gain.price (Chain.n L) s.2.1 (Direct.right (dst j)) = _ at eq
      change ∃ e ∈ l, Active L q U b x
        (post L q s (src j) (dst j) (0-Gain.price (Chain.n L) s.2.1 (Direct.right (dst j))))
        (l.erase e)
      rw [eq]
      exact ⟨j,hj,h.after data large hj⟩
    | none =>
      obtain ⟨i,hi,hit⟩ := leaf h.free hn
      have bound := fits data (h.sub hi)
      rcases hit with h₁|h₂
      · exact (no_row h.left h.nd hl hi bound.1 h₁).elim
      · have inj : Function.Injective swap := fun _ _ eq => congrArg swap eq
        exact (no_row h.right (h.nd.map inj) hr (List.mem_map_of_mem hi) bound.2 h₂).elim

theorem trace (data : Trans.Data L q U d b) (large : 1 ≤ L)
    (h : Active L q U b x s l) (fuel : ListE) (len : l.length = fuel.length) :
    let g := (fuel.foldl (fun s _ => tick L q s) s).2.2
    ∀ i ∈ b, val L q g i = Trans.normalized U x i := by
  induction fuel generalizing s l with
  | nil =>
    have hl : l = [] := List.length_eq_zero_iff.mp len
    exact fun i hi => h.written i hi (by simp [hl])
  | cons a fuel ih =>
    have ne : l ≠ [] := by intro he; simp [he] at len
    obtain ⟨i,hi,next⟩ := h.one data large ne
    exact ih next (by rw [List.length_erase_of_mem hi,len,List.length_cons]; omega)

theorem solve_spec (data : Trans.Data L q U d b) (large : 1 ≤ L)
    (sub : l ⊆ b) (nd : l.Nodup) (free : Free l) (bal : Trans.Bal U d l x) :
    ∀ i ∈ b, val L q (solve L q d l) i = Trans.normalized U (Trans.lift0 l x) i := by
  have hx : Trans.Bal U d l (Trans.lift0 l x) := Trans.lift_bal (List.Subset.refl l) bal
  have write : ∀ i ∈ b, i ∉ l → Trans.lift0 l x i = 0 := fun _ _ hn => if_neg hn
  exact trace data large (begin_active data sub nd free hx write) l rfl

end
end GM.Leaves
