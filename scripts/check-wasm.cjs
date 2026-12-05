const assert = require("node:assert/strict");
const { execFileSync } = require("node:child_process");
const path = require("node:path");

const build = path.resolve(__dirname, "../.lake");
const commands = ["act 0", "start 1 01", "act 0", "act 999", "undo", "act 0", "start 2 01"];
const options = { input: `${commands.join("\n")}\nquit\n`, encoding: "utf8" };
const native = execFileSync(path.join(build, "build/bin/riftbound-live"), options);
const wasm = execFileSync(process.execPath, [path.join(build, "wasm/output/riftbound.js")], options);

const replies = wasm.trimEnd().split("\n");
assert.equal(replies.length, commands.length);
for (const [index, expected] of native.trimEnd().split("\n").entries()) {
  assert.equal(replies[index], expected, commands[index]);
}
assert.equal(wasm, native);

const [beforeStart, started, acted, invalid, undone, redone, restarted] = replies.map(JSON.parse);
assert.equal(typeof beforeStart.error, "string");
assert.equal(started.seed, 1);
assert.ok(started.legal.length > 0);
assert.ok(acted.steps.length > 0);
assert.equal(typeof invalid.error, "string");
assert.ok(Number.isInteger(undone.truncate));
assert.deepEqual(undone.legal, started.legal);
assert.deepEqual(redone, acted);
assert.equal(restarted.seed, 2);
console.log("WebAssembly live replies match the native engine.");
