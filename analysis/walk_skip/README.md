# Flag-grab walk-skip exploration

`ws.c` inspects or searches positions near flagpoles and other terrain.
It starts from the state after the specified aligned movie frame.

```sh
mkdir -p scratch
cc -O2 emu/nes.c analysis/walk_skip/ws.c -o scratch/ws
scratch/ws "$ROM" "$TAS" trace 1283 1286
```

`trace`, `map` and `foes` inspect a movie. `bfs` and `fastjump`
explore selected continuations. The `jumpgrid` and `inground` commands
edit the starting state, which is useful for isolating a mechanism.
See the command usage in [`ws.c`](ws.c).

The searches restrict the frontier and merge states by selected player
bytes, so a failure proves nothing. That the walk skip cannot come early
enough in World 1-1 is part of [the proof](../../docs/proof.md).
