# 端点配列の定理と読み手向け再述の同値性

[主定理の命題](../GMP/Solver/Main.lean#L19)は端点配列と閉路を使い、[再述](../scripts/Statement.lean#L31)は辺のラベルと次数を使う。配布版の [`expand`](../scripts/Statement.lean#L48) が前者から後者を導く。逆向きにも、手続き `c`、定数 `C`、全入力での実行規則 `exec` をそのまま使える。

`lake build GMP` の後、プロジェクト直下で次を実行する。再述の定義と順向きの証明を読み、逆向きの証明と合わせて標準入力から Lean に渡す。配布ファイルの書き換えは不要である。

```sh
(
  echo 'import GMP.Solver.Main'
  sed -n '13,58p' scripts/Statement.lean
  cat <<'LEAN'
theorem same_claim : statement ↔ GMP.MainStatement := by
  refine ⟨?_, expand⟩
  rintro ⟨c, _, _, exec, _, _, _, C, pos, solves⟩
  refine ⟨c, C, pos, exec, ?_⟩
  intro n m a valid
  specialize solves n m (GMP.Endpoints.graph valid).edge
  have arr : raw (GMP.Endpoints.graph valid).edge = (n, a) :=
    GMP.Endpoints.roundtrip valid
  rw [arr] at solves
  simp only [← GMP.Instance.forest_iff_no_cycle]
  exact solves

#check same_claim
#print axioms same_claim
end ProjectReview
LEAN
) | lake env lean -DwarningAsError=true --stdin
```

[`roundtrip`](../GMP/Solver/Endpoints.lean#L43) はグラフから元の配列を復元し、[`forest_iff_no_cycle`](../GMP/Cycles.lean#L161) はループと平行辺を含め閉路の有無を次数の条件に移す。出力には同値命題と `propext`、`Classical.choice`、`Quot.sound` の三つの公理が表示される。
