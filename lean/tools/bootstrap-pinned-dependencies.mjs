// Fetch exact source commits from lake-manifest.json. Never fetch Lean caches.
// Existing checkouts are verified, never reset, cleaned, or overwritten.
import fs from 'node:fs';
import path from 'node:path';
import cp from 'node:child_process';
import { fileURLToPath } from 'node:url';

const defaultRoot = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const verifyOnly = process.argv[2] === '--verify-only';
if (process.argv.length > (verifyOnly ? 4 : 2)) throw new Error('Unexpected arguments');
const root = verifyOnly && process.argv[3] ? path.resolve(process.argv[3]) : defaultRoot;
const manifest = JSON.parse(fs.readFileSync(path.join(root, 'lake-manifest.json'), 'utf8'));
const git = (args, cwd) => cp.execFileSync('git', args,
  { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }).trim();
if (manifest.packagesDir !== '.lake/packages') throw new Error('Unexpected dependency directory');
const names = new Set();
for (const dep of manifest.packages) {
  if (dep.type !== 'git' || dep.subDir !== null || !/^[A-Za-z0-9_-]+$/.test(dep.name) ||
      !/^[0-9a-f]{40}$/.test(dep.rev) || !/^https:\/\/github\.com\/[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/.test(dep.url) ||
      names.has(dep.name)) throw new Error('Invalid or unsupported dependency entry');
  names.add(dep.name);
}
// Verify ALL existing destinations before creating any new one.
for (const dep of manifest.packages) {
  const dest = path.join(root, manifest.packagesDir, dep.name);
  if (!fs.existsSync(dest)) {
    if (verifyOnly) throw new Error('Missing pinned checkout: ' + dep.name);
    continue;
  }
  if (!fs.lstatSync(dest).isDirectory() || fs.lstatSync(dest).isSymbolicLink() ||
      git(['rev-parse', 'HEAD'], dest) !== dep.rev ||
      git(['status', '--porcelain', '--untracked-files=no'], dest)) {
    throw new Error('Existing checkout is not the clean exact pin; preserve and inspect it: ' + dep.name);
  }
}
for (const dep of manifest.packages) {
  const dest = path.join(root, manifest.packagesDir, dep.name);
  if (!fs.existsSync(dest)) {
    fs.mkdirSync(dest, { recursive: true });
    git(['init', '--quiet'], dest);
    git(['config', 'core.autocrlf', 'false'], dest);
    git(['remote', 'add', 'origin', dep.url], dest);
    git(['fetch', '--quiet', '--depth=1', 'origin', dep.rev], dest);
    git(['checkout', '--quiet', '--detach', dep.rev], dest);
    if (git(['rev-parse', 'HEAD'], dest) !== dep.rev ||
        git(['status', '--porcelain', '--untracked-files=no'], dest)) {
      throw new Error('Fetched checkout does not match its exact pin: ' + dep.name);
    }
  }
}
console.log(JSON.stringify({ root, mode: verifyOnly ? 'read-only verification' : 'source bootstrap',
  dependencies: manifest.packages.length, exactPinsVerified: true,
  cacheDownloaded: false, proofCompilationPerformed: false }));
